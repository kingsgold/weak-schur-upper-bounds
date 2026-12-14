#!/usr/bin/env python3
"""Compile and replay finite Weak Schur upper-bound checks on both deficit.cpp and joint.cpp.

Tiers:
  fast  - WS(5)<=645 (D=4), WS(6)<=3909 (D=2), WS(7)<=27396 (D=1)
  sharp - WS(5)<=644 (D=5), WS(6)<=3908 (D=3), WS(7)<=27396 (D=1)
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import itertools
from math import comb
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

SCRIPTS_DIR = Path(__file__).resolve().parent
CHECKS_DIR = SCRIPTS_DIR.parent / "checks"

# k: (horizon, lag count, total deficit, expected search nodes, expected deepest prefix)
FAST_CASES = {
    5: (270, 8, 4, 26296790, 109),
    6: (410, 9, 2, 5127721, 163),
    7: (690, 10, 1, 6406193, 319),
}

SHARP_CASES = {
    5: (270, 8, 5, 279755466, 119),
    6: (410, 9, 3, 214704688, 203),
    7: (690, 10, 1, 6406193, 319),
}


def require(ok: bool, detail: object) -> None:
    if not ok:
        raise RuntimeError(str(detail))


def weak_compositions(d: int, k: int) -> list[tuple[int, ...]]:
    out = []
    for bars in itertools.combinations(range(d + k - 1), k - 1):
        prev = -1
        parts = []
        for b in bars:
            parts.append(b - prev - 1)
            prev = b
        parts.append(d + k - 1 - prev - 1)
        out.append(tuple(parts))
    return out


def b_seq(n: int) -> int:
    b = 2
    for i in range(1, n + 1):
        b = i * b + 2
    return b


def _run_vec_worker(job: tuple[str, int, int, int, int, tuple[int, ...], int]) -> tuple[tuple[int, ...], int, str]:
    exe, k, h, lags, d, vec, timeout_s = job
    vstr = ",".join(map(str, vec))
    proc = subprocess.run(
        ["nice", "-n", "10", exe, str(k), str(h), str(lags), str(d), "--vec", vstr],
        cwd=SCRIPTS_DIR,
        env=dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1"),
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=timeout_s,
        check=False,
    )
    return vec, proc.returncode, proc.stdout.strip()


def run_single(exe: Path, label: str, k: int, params: tuple[int, int, int, int, int], workers: int, log_lines: list[str]) -> tuple[int, int]:
    h, r, d, expected_nodes, expected_depth = params
    count = comb(k + d - 1, d)
    is_joint = label == "joint"
    total_nodes = 0
    top_depth = 0
    seen: set[tuple[int, ...]] = set()

    if workers <= 1:
        proc = subprocess.run(
            ["nice", "-n", "10", str(exe), str(k), str(h), str(r), str(d)],
            cwd=SCRIPTS_DIR,
            env=dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1"),
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=3600,
            check=False,
        )
        require(proc.returncode == 0, f"{label} exit {proc.returncode}: {proc.stdout[-200:]}")
        text = proc.stdout
        log_lines.extend(text.splitlines())
        if is_joint:
            m = re.fullmatch(fr"k={k} H={h} lags={r} loss<={d} nodes=(\d+) deepest=(\d+) excluded", text.strip())
            require(m is not None, f"Unexpected joint output: {text!r}")
            total_nodes = int(m[1])
            top_depth = int(m[2])
            seen_count = count
        else:
            for line in text.splitlines():
                m = re.fullmatch(fr"k={k} H={h} lags={r} deficits=([ 0-9]+): nodes=(\d+) deepest=(\d+) excluded", line)
                require(m is not None, line)
                v = tuple(map(int, m[1].split()))
                require(len(v) == k and sum(v) == d and min(v) >= 0 and v not in seen, v)
                seen.add(v)
                total_nodes += int(m[2])
                top_depth = max(top_depth, int(m[3]))
            seen_count = len(seen)
    else:
        vecs = weak_compositions(d, k)
        vecs.sort(reverse=True)
        jobs = [(str(exe), k, h, r, d, v, 3600) for v in vecs]
        with ProcessPoolExecutor(max_workers=workers) as ex:
            for v, rc, out in ex.map(_run_vec_worker, jobs):
                require(rc == 0, f"{label} k={k} vec={v} rc={rc} out={out!r}")
                log_lines.append(f"{out} [vec={','.join(map(str, v))}]" if is_joint else out)
                if is_joint:
                    m = re.fullmatch(fr"k={k} H={h} lags={r} loss<={d} nodes=(\d+) deepest=(\d+) excluded", out)
                    require(m is not None, f"Unexpected joint vec output: {out!r}")
                    total_nodes += int(m[1])
                    top_depth = max(top_depth, int(m[2]))
                else:
                    m = re.fullmatch(fr"k={k} H={h} lags={r} deficits=([ 0-9]+): nodes=(\d+) deepest=(\d+) excluded", out)
                    require(m is not None, out)
                    pv = tuple(map(int, m[1].split()))
                    require(pv == v and pv not in seen, (pv, v))
                    total_nodes += int(m[2])
                    top_depth = max(top_depth, int(m[3]))
                seen.add(v)
        seen_count = len(seen)

    require((seen_count, total_nodes, top_depth) == (count, expected_nodes, expected_depth),
            f"{label} k={k}: got {(seen_count, total_nodes, top_depth)}, expected {(count, expected_nodes, expected_depth)}")
    excluded = k * b_seq(k - 1) - d
    require(2 * r <= h <= excluded // 2, "parameter range")
    print(f"[{label}] WS({k}) <= {excluded - 1}: excluded N={excluded}, {count} vectors, {total_nodes} nodes, deepest={top_depth}", flush=True)
    return total_nodes, top_depth


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tier", choices=["fast", "sharp"], default="fast")
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--second", action="store_true", help="only run joint.cpp")
    parser.add_argument("--both", action="store_true", help="run both deficit.cpp and joint.cpp and check equality")
    parser.add_argument("--save-checks", action="store_true", help="write full logs to checks/")
    parser.add_argument("--k", type=int, choices=[5, 6, 7], help="only one k (default: all three)")
    args = parser.parse_args()

    cases = SHARP_CASES if args.tier == "sharp" else FAST_CASES
    ks = [args.k] if args.k else [5, 6, 7]
    engines = ["deficit", "joint"] if args.both else (["joint"] if args.second else ["deficit"])

    with TemporaryDirectory(dir=SCRIPTS_DIR) as tmp:
        env = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", TMPDIR=tmp)
        results: dict[tuple[str, int], tuple[int, int]] = {}
        for eng in engines:
            src = SCRIPTS_DIR / f"{eng}.cpp"
            exe = Path(tmp) / eng
            subprocess.run(["g++", "-std=c++17", "-O3", str(src), "-o", str(exe)], cwd=SCRIPTS_DIR, env=env, check=True)
            ctl = subprocess.run([str(exe), "2", "8", "4", "0"], cwd=SCRIPTS_DIR, env=env, text=True, stdout=subprocess.PIPE, check=False)
            require(ctl.returncode == 1 and "11212221" in ctl.stdout, f"{eng} WS(2) control failed: {ctl.stdout}")
            print(f"[{eng}] Control WS(2): 11212221 survives", flush=True)
            logs: list[str] = []
            for k in ks:
                results[(eng, k)] = run_single(exe, eng, k, cases[k], args.workers, logs)
            if args.save_checks and not args.k:
                CHECKS_DIR.mkdir(parents=True, exist_ok=True)
                prefix = "sharp" if args.tier == "sharp" else "fast"
                (CHECKS_DIR / f"{prefix}_{eng}.txt").write_text("\n".join(logs) + "\n", encoding="ascii")

        if args.both:
            for k in ks:
                require(results[("deficit", k)] == results[("joint", k)], f"mismatch at k={k}")
                print(f"[AGREE] k={k}: deficit.cpp and joint.cpp match exactly ({results[('deficit', k)]})", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
