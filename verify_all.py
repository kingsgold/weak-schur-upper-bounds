#!/usr/bin/env python3
"""End-to-end verification suite for the weak_schur_release bundle."""

from __future__ import annotations

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parent
SCRIPTS = ROOT / "scripts"
CHECKS = ROOT / "checks"
CERTS = ROOT / "certificates"
LEAN_MIRROR = ROOT / "lean" / "WeakSchurStrictUpperBound.lean"
PR_REPO = ROOT / "leaps_in_bounds_pr"
PR_LEAN = PR_REPO / "formal" / "LeapsInBounds" / "Proofs" / "WeakSchurStrictUpperBound.lean"

EXPECTED_LEAN_BOUNDS = [
    (5, 649),
    (6, 3911),
    (7, 27397),
    (8, 219199),
    (9, 1972817),
    (10, 19728199),
    (11, 217010221),
    (12, 2604122687),
    (13, 33853594969),
    (14, 473950329607),
]

SHARP_TARGETS = {
    5: (270, 8, 5, 126, 279755466, 119),
    6: (410, 9, 3, 56, 214704688, 203),
    7: (690, 10, 1, 7, 6406193, 319),
}


def run_cmd(cmd: list[str], cwd: Path = ROOT, timeout: int = 300) -> str:
    env = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
    proc = subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True, timeout=timeout, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"Command failed ({proc.returncode}): {' '.join(cmd)}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}")
    return proc.stdout


def check_lean_bundle() -> dict:
    assert LEAN_MIRROR.exists(), f"Missing Lean proof: {LEAN_MIRROR}"
    lean_src = LEAN_MIRROR.read_text(encoding="utf-8")
    lean_bytes = LEAN_MIRROR.stat().st_size
    assert lean_bytes <= 499_000, f"Lean proof too large for 500,000-byte cap: {lean_bytes}"

    for bad in ("set_option maxHeartbeats",):
        assert bad not in lean_src, f"Forbidden token {bad} found in Lean source"
    non_doc_lines = [
        line for line in lean_src.splitlines()
        if "`native_decide`" not in line and not line.lstrip().startswith("--")
    ]
    for line in non_doc_lines:
        assert not re.search(r"\bsorry\b", line), f"sorry found: {line}"
        assert "native_decide" not in line, f"native_decide found: {line}"

    pr_checked = PR_REPO.exists()
    if pr_checked:
        assert PR_LEAN.exists(), f"Missing PR Lean proof: {PR_LEAN}"
        pr_src = PR_LEAN.read_text(encoding="utf-8")
        assert pr_src == lean_src, "Lean mirror differs from leaps_in_bounds_pr source"

        git_st = run_cmd(["git", "-C", str(PR_REPO), "status", "--short"]).strip().splitlines()
        for entry in git_st:
            assert entry.startswith("?? "), f"Tracked upstream file modified in leaps_in_bounds_pr: {entry}"

        yml_dir = PR_REPO / "certificates" / "weak-schur"
        for k, val in EXPECTED_LEAN_BOUNDS:
            yp = yml_dir / f"weak-schur-{k}-upper-{val}.yml"
            assert yp.exists(), f"Missing YAML certificate: {yp}"
            total_evidence = lean_bytes + yp.stat().st_size
            assert total_evidence <= 500_000, f"Exceeds leaps-in-bounds MAX_EVIDENCE_BYTES (500,000): {yp.name} + Lean = {total_evidence}"
            text = yp.read_text(encoding="utf-8")
            assert f"constant: weak-schur-{k}" in text
            assert f"value: {val}" in text
            assert f"LeapsInBounds.Proofs.WeakSchurStrictUpperBound.weakUpper_{k}_{val}" in text

    lean_chk = CHECKS / "lean_check.txt"
    assert lean_chk.exists(), "Missing checks/lean_check.txt"
    chk_txt = lean_chk.read_text(encoding="utf-8")
    assert "checked_count=10" in chk_txt
    assert "check_lean_rc=0" in chk_txt
    assert "check_lean_output={}" in chk_txt
    for k, val in EXPECTED_LEAN_BOUNDS:
        assert f"weak-schur-{k}-upper-{val}: LeapsInBounds.Proofs.WeakSchurStrictUpperBound.weakUpper_{k}_{val} -> args=[{k}, {val}]" in chk_txt
    for sym in ["weakSchur_lt", "weakUpperBound_strict"] + [f"weakUpper_{k}_{v}" for k, v in EXPECTED_LEAN_BOUNDS]:
        pat = re.compile(rf"'LeapsInBounds\.Proofs\.WeakSchurStrictUpperBound\.{sym}' depends on axioms:\s*\[([^\]]+)\]", re.MULTILINE)
        m = pat.search(chk_txt)
        assert m is not None, f"Missing axiom print for {sym}"
        axioms = {a.strip() for a in m.group(1).split(",")}
        assert axioms <= {"propext", "Classical.choice", "Quot.sound"}, f"Unexpected axioms for {sym}: {axioms}"

    return {
        "lean_lines": len(lean_src.splitlines()),
        "lean_bytes": lean_bytes,
        "yaml_count": len(EXPECTED_LEAN_BOUNDS),
        "max_evidence_bytes_ok": True,
        "check_lean_output": "{}",
        "axioms_only_standard": True,
        "pr_workspace_checked": pr_checked,
    }


def check_sharp_logs() -> dict:
    d_path = CHECKS / "sharp_deficit.txt"
    j_path = CHECKS / "sharp_joint.txt"
    assert d_path.exists() and j_path.exists(), "Missing sharp verification logs in checks/"

    d_stats = {k: [0, 0, 0] for k in SHARP_TARGETS}  # vecs, nodes, deepest
    for line in d_path.read_text(encoding="ascii").splitlines():
        m = re.fullmatch(r"k=(\d+) H=(\d+) lags=(\d+) deficits=([ 0-9]+): nodes=(\d+) deepest=(\d+) excluded", line)
        assert m is not None, f"Unexpected deficit line: {line}"
        k, h, r, nodes, depth = int(m[1]), int(m[2]), int(m[3]), int(m[5]), int(m[6])
        assert (h, r) == SHARP_TARGETS[k][:2]
        d_stats[k][0] += 1
        d_stats[k][1] += nodes
        d_stats[k][2] = max(d_stats[k][2], depth)

    j_stats = {k: [0, 0, 0] for k in SHARP_TARGETS}
    for line in j_path.read_text(encoding="ascii").splitlines():
        m = re.fullmatch(r"k=(\d+) H=(\d+) lags=(\d+) loss<=(\d+) nodes=(\d+) deepest=(\d+) excluded \[vec=[0-9,]+\]", line)
        assert m is not None, f"Unexpected joint line: {line}"
        k, h, r, d, nodes, depth = int(m[1]), int(m[2]), int(m[3]), int(m[4]), int(m[5]), int(m[6])
        assert (h, r, d) == SHARP_TARGETS[k][:3]
        j_stats[k][0] += 1
        j_stats[k][1] += nodes
        j_stats[k][2] = max(j_stats[k][2], depth)

    summary = {}
    for k, (h, r, d, exp_cnt, exp_nodes, exp_depth) in SHARP_TARGETS.items():
        assert tuple(d_stats[k]) == (exp_cnt, exp_nodes, exp_depth), (k, d_stats[k])
        assert tuple(j_stats[k]) == (exp_cnt, exp_nodes, exp_depth), (k, j_stats[k])
        summary[str(k)] = {"vectors": exp_cnt, "nodes": exp_nodes, "deepest": exp_depth}

    controls = {}
    with TemporaryDirectory(dir=SCRIPTS) as tmp:
        for eng in ("deficit", "joint"):
            exe = Path(tmp) / eng
            run_cmd(["g++", "-std=c++17", "-O3", str(SCRIPTS / f"{eng}.cpp"), "-o", str(exe)])
            proc = subprocess.run([str(exe), "2", "8", "4", "0"], cwd=SCRIPTS, text=True, capture_output=True, check=False)
            assert proc.returncode == 1 and "11212221" in proc.stdout, (eng, proc.returncode, proc.stdout)
            controls[eng] = "11212221"
    return {"agree": True, "controls": controls, "cases": summary}


def lint_paper_tex(tex_path: Path) -> dict:
    txt = tex_path.read_text(encoding="utf-8")
    lines = [re.sub(r"(?<!\\)%.*$", "", raw) for raw in txt.splitlines()]
    body = "\n".join(lines)
    stripped = body.replace(r"\{", "").replace(r"\}", "")
    depth = 0
    for ch in stripped:
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            assert depth >= 0, "Negative brace depth in paper.tex"
    assert depth == 0, f"Unbalanced braces in paper.tex: depth={depth}"

    stack: list[str] = []
    for kind, name in re.findall(r"\\(begin|end)\{([^}]+)\}", body):
        if kind == "begin":
            stack.append(name)
        else:
            assert stack and stack[-1] == name, f"Mismatched LaTeX env: {name} vs {stack}"
            stack.pop()
    assert not stack, f"Unclosed LaTeX environments: {stack}"

    labels = set(re.findall(r"\\label\{([^}]+)\}", body))
    refs = set(re.findall(r"\\(?:ref|eqref)\{([^}]+)\}", body))
    missing_refs = sorted(refs - labels)
    assert not missing_refs, f"Undefined LaTeX refs: {missing_refs}"

    cites = set(re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", body))
    bib_items = set(re.findall(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", body))
    cite_keys = {k.strip() for grp in cites for k in grp.split(",")}
    missing_cites = sorted(cite_keys - bib_items)
    assert not missing_cites, f"Undefined LaTeX citations: {missing_cites}"

    align_envs = {"tabular", "tabular*", "align", "align*", "aligned", "array", "cases", "matrix", "pmatrix", "bmatrix", "split", "eqnarray", "eqnarray*"}
    env_stack: list[str] = []
    for lineno, line in enumerate(lines, 1):
        assert "`" not in re.sub(r"``", "", line), f"Raw markdown backtick on paper.tex:{lineno}: {line}"
        no_urls = re.sub(r"\\(?:url|href)\{[^}]*\}", "", line)
        for tok in re.finditer(r"\\(begin|end)\{([^}]+)\}|(?<!\\)&", no_urls):
            if tok.group(1) == "begin":
                env_stack.append(tok.group(2))
            elif tok.group(1) == "end":
                if env_stack:
                    env_stack.pop()
            else:
                assert any(e in align_envs for e in env_stack), f"Unescaped '&' outside alignment env on paper.tex:{lineno}: {line}"

    return {"lines": len(txt.splitlines()), "labels": len(labels), "refs": len(refs), "bib_items": len(bib_items)}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--replay-fast", action="store_true", help="Also run fast C++ replay (~10s)")
    ap.add_argument("--replay-sharp", action="store_true", help="Also re-run sharp C++ replay (~26m)")
    args = ap.parse_args()

    t0 = time.time()
    report: dict[str, object] = {"checks": {}}
    checks: dict[str, object] = {}

    strict_out = run_cmd([sys.executable, "-B", str(SCRIPTS / "strict.py")])
    assert "length 22: 0" in strict_out and "Equality impossible at all k >= 3." in strict_out
    checks["strict_py"] = {"passed": True, "max_len": 22}

    cert_out = run_cmd([sys.executable, "-B", str(SCRIPTS / "gen_lean_cert.py"), "--check"])
    assert "CERT_OK lags=10 max_len=20 branches=741 triples=444 roots=1057 in_lags=4 out_lags=2082 chunks=515 top_w=16" in cert_out
    checks["gen_lean_cert"] = {"passed": True, "summary": cert_out.strip()}

    checks["lean_bundle"] = {"passed": True, **check_lean_bundle()}
    checks["sharp_cpp"] = {"passed": True, **check_sharp_logs()}

    if args.replay_fast:
        run_cmd([sys.executable, "-B", str(SCRIPTS / "replay_upper.py"), "--tier", "fast", "--both", "--workers", "8"], timeout=600)
        checks["replay_fast"] = {"passed": True}
    if args.replay_sharp:
        run_cmd([sys.executable, "-B", str(SCRIPTS / "replay_upper.py"), "--tier", "sharp", "--both", "--workers", "8", "--save-checks"], timeout=3600)
        checks["replay_sharp"] = {"passed": True}

    shift_out = run_cmd([sys.executable, "-B", str(SCRIPTS / "shift_bound.py")])
    assert "q=10 FIRST orbit: eliminated by Z-additivity on T" in shift_out
    assert "Control: the known tail-2 first row reaches the bulk." in shift_out
    for u in (1, 3, 7, 9):
        assert f"unit={u}:" in shift_out and "reaching bulk=0" in shift_out
    checks["shift_bound"] = {"passed": True}

    weak_b_out = run_cmd([sys.executable, "-B", str(SCRIPTS / "weak_bound.py")])
    assert "q 13 orbits, triangle, lifts, differences [299, 169, 11, 10]" in weak_b_out
    assert "q 14 orbits, triangle, lifts, differences [543, 15, 0, 0]" in weak_b_out
    checks["weak_bound"] = {"passed": True}

    weak_e_out = run_cmd([sys.executable, "-B", str(SCRIPTS / "weak_ends.py")])
    assert "width=13, tail=9, depth=13: remaining=340" in weak_e_out
    assert "width=13, tail=9, depth=52: remaining=0" in weak_e_out
    checks["weak_ends"] = {"passed": True}

    box_out = run_cmd([sys.executable, "-B", str(SCRIPTS / "check_boxes.py")])
    assert "S(8) width=4095, tail=1750, union violations=0" in box_out
    assert "S(10) width=43713, tail=18660, union violations=0" in box_out
    checks["check_boxes"] = {"passed": True}

    w8 = run_cmd([sys.executable, "-B", str(SCRIPTS / "verify.py"), "S", "8", "5845", str(CERTS / "witness_S8_5845.txt")]).strip()
    w10 = run_cmd([sys.executable, "-B", str(SCRIPTS / "verify.py"), "S", "10", "62373", str(CERTS / "witness_S10_62373.txt")]).strip()
    w9 = run_cmd([sys.executable, "-B", str(SCRIPTS / "verify.py"), "WS", "9", "23382", str(CERTS / "witness_WS9_23382.txt")]).strip()
    assert "monochromatic triples=0" in w8 and "monochromatic triples=0" in w10 and "monochromatic triples=0" in w9
    checks["witnesses"] = {"passed": True, "outputs": [w8, w10, w9]}

    checks["paper_tex"] = {"passed": True, **lint_paper_tex(ROOT / "paper.tex")}

    report["all_passed"] = True
    report["elapsed_seconds"] = round(time.time() - t0, 2)
    report["checks"] = checks

    out_path = ROOT / "verification_report.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
