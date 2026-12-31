"""Offline verification. All generated files live in a new scratch directory."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = {
    'Bridge': ('Init', 19), 'Interior': ('Bridge', 6),
    'Boundary': ('Interior', 8), 'Echo': ('Boundary', 6),
    'Capacity': ('Init', 6), 'Mass': ('Capacity', 3), 'Pivot': ('Capacity', 4),
}
EXPECTED = {
    'five': [[5, 6, 28, 28, 66347, 201381, 55, 5],
             [8, 5, 21, 51, 45455, 181455, 55, 8]],
    'uniform': [[62, 5, 21, 139, 115008, 636149, 55, 27]],
    'abcc': [[11, 6, 212, 1030, 69, 9, 10], [11, 7, 2309, 11954, 79, 10, 11]],
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def invoke(cmd, wd, expected=0, **extra):
    proc = subprocess.run(cmd, cwd=wd, env={**os.environ, **extra},
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode != expected:
        raise RuntimeError((cmd, proc.returncode, proc.stdout[-2000:]))
    return proc.stdout


def formal(wd):
    pin = (ROOT/'lean-toolchain').read_text().strip()
    require(pin == 'leanprover/lean4:v4.36.0', 'toolchain pin')
    os.environ['ELAN_TOOLCHAIN'] = pin
    core = str(min(os.sched_getaffinity(0)))
    single = ['taskset', '-c', core]
    version = invoke(single + ['lean', '--version'], wd)
    require('version 4.36.0,' in version, 'Lean version')
    print('Lean 4.36.0, one CPU, trust=0', flush=True)
    env = dict(LEAN_PATH=str(wd))
    compiler = single + ['lean', '--trust=0', '-j1', '-s8192']
    reports = {}
    for name, (dep, count) in MODULES.items():
        filename = name+'.lean'
        src = (wd/filename).read_text()
        require(re.findall(r'^import (.+)$', src, re.M) == [dep], 'wrong dependency')
        names = re.findall(r'^(?:private )?theorem (\w+)', src, re.M)
        require(len(names) == count and src.count('#print axioms ') == count, 'declarations')
        log = invoke(compiler+['-o', name+'.olean', filename], wd, **env)
        checked = {}
        for line in log.splitlines():
            match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
            if match:
                axioms = match[2].split(', ')
                require(set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}, line)
            else:
                match = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
                require(match is not None, 'unexpected diagnostic: '+line)
                axioms = []
            checked[match[1].split('.')[-1]] = axioms
        require(len(checked) == count and set(checked) == set(names), 'declaration mismatch')
        print('checked', name, len(checked), 'declarations; replaying imports', flush=True)
        kernel = invoke(single+['leanchecker', '--fresh', '-v', name], wd, **env)
        require(kernel.strip() == 'replaying '+name+' with --fresh', kernel)
        reports[name] = checked
        print(kernel.strip(), flush=True)

    # Damage the statement, not the parser. Missing imports cannot count as rejection.
    text = (wd/'Mass.lean').read_text()
    equality = 'N + D = k*B (k-1)'
    require(text.count(equality) == 1, 'unexpected identity')
    (wd/'Wrong.lean').write_text(text.replace(equality, equality+' + 1'))
    failed = invoke(compiler+['Wrong.lean'], wd, expected=1, **env)
    require('error' in failed and not any(x in failed for x in
            ('unknown module', 'unknown identifier', 'unexpected token')), 'wrong failure')
    return reports


def trees(wd):
    suite = wd.name
    (wd/'build').mkdir()
    (wd/'runs').mkdir()
    print('Compiling', suite, flush=True)
    invoke(['g++', '-std=c++17', '-O3', '-Wall', '-Wextra', '-Werror',
            'tree.cpp', '-o', 'build/tree'], wd)
    cmd = [sys.executable, '-B', 'compare.py']
    if suite != 'abcc':
        shutil.copyfile(ROOT/'compare.py', wd/'compare.py')
        error = invoke(cmd+['--bad-word'], wd, expected=1)
        require(error.strip().endswith('ValueError: distinct sum'), 'wrong negative control')
    log = invoke(cmd, wd)
    rows = [line[8:] for line in log.splitlines() if line.startswith('SUMMARY ')]
    require(len(rows) == 1, 'missing or duplicate result')
    report = json.loads(rows[0])
    if suite == 'abcc':
        totals = []
        for entry in report['results']:
            tree = entry['tree']
            require(tree['condition'] == 'ABCC' and tree['min_k'] == 5
                    and tree['H'] == 80 and entry['dual_replay'], 'scope')
            totals.append([tree[k] for k in ('width','D','nodes','edges','depth',
                                             'peak','largest_rank_tried')])
            require(len(entry['negative_controls']) >= 21, 'missing controls')
    else:
        report['controls']['bad_word'] = 'exit 1: distinct sum'
        require(len(report['controls']) >= 30, 'missing controls')
        totals = report['rows']
    require(totals == EXPECTED[suite], (suite, totals))
    print('Verified', suite, totals, flush=True)
    return report


def arithmetic():
    b = [2]
    for k in range(1,10):
        b.append(k*b[-1]+2)
    bounds = {k: [b[k]-8, b[k]-10] for k in range(5,10)}
    bounds[5][0] = 5*b[4]-6-1
    require(bounds == {5:[643,642], 6:[3906,3904], 7:[27392,27390],
                       8:[219194,219192], 9:[1972812,1972810]}, 'bound table')
    return bounds


def main():
    require(__debug__ and len(sys.argv) == 1, 'use python3 -B verify_all.py')
    jobs = int(os.environ.get('JOBS', '1'))
    require(1 <= jobs <= 5, 'JOBS outside 1..5')
    os.environ['JOBS'] = str(jobs)
    for name in ('PIN', 'TRACE', 'LEAN_NUM_THREADS', 'LEAN_PATH'):
        os.environ.pop(name, None)
    os.environ.update(MIMALLOC_ARENA_RESERVE='65536', MIMALLOC_MAX_VABITS='44',
                      MIMALLOC_RETRY_ON_OOM='0', LEAN_STACK_SIZE_KB='8192')
    with tempfile.TemporaryDirectory() as tmp:
        wd = Path(tmp).resolve()
        print('Python', sys.version.split()[0], 'GCC', invoke(
              ['g++', '-dumpfullversion'], wd).strip(), 'workers', jobs, flush=True)
        for d in ['lean', *EXPECTED]:
            (wd/d).mkdir()
            for f in (ROOT/d).iterdir():
                require(f.is_file() and not f.is_symlink() and
                        f.suffix in {'.cpp','.hpp','.py','.lean'}, 'unexpected input: '+f.name)
                shutil.copyfile(f, wd/d/f.name)
        evidence = {'bounds': arithmetic()}
        for suite in ('abcc', 'five', 'uniform'):
            evidence[suite] = trees(wd/suite)
        evidence['lean'] = formal(wd/'lean')
        evidence['negative_identity'] = 'exit 1'
        print('RESULT', json.dumps(evidence, sort_keys=True))
    print('PASS: 220 trees, 1031969 attempted edges, 7 Lean modules')


if __name__ == '__main__':
    main()
