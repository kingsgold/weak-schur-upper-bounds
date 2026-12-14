# Strict Weak Schur Upper Bounds and Optimal Two-Color Shifted Templates

Companion code, Lean 4 formalization, and verification logs for [paper.tex](paper.tex).

## Summary of Results

1. **General strict upper bound (Lean 4):** $\mathrm{WS}(k) \le k\,B_{k-1} - 1 = 2\lfloor e\,k!\rfloor - 3$ for all $k \ge 3$ ($B_0 = 2$, $B_f = f\,B_{f-1} + 2$). Formalized in [lean/WeakSchurStrictUpperBound.lean](lean/WeakSchurStrictUpperBound.lean) against `daniel-munro/leaps-in-bounds` commit `ca50e0805a58db3c587b2341baa3305013004ddb`, lowering every upper bound for $5 \le k \le 14$ by $1$ relative to `ca50e0805a58`.
2. **Sharp upper bounds (`k = 5, 6, 7`):** Exhaustive prefix propagation in [scripts/deficit.cpp](scripts/deficit.cpp) and [scripts/joint.cpp](scripts/joint.cpp) yields $\mathrm{WS}(5) \le 644$, $\mathrm{WS}(6) \le 3908$, and $\mathrm{WS}(7) \le 27{,}396$, with matching node counts and deepest prefix lengths across both implementations.
3. **Shifted-template limits:** With two new colors and arbitrary integer bulk shifts ($p \ge 10h + 100$), optimal `(width, tail)` is $(10, 2)$ for strong Schur templates and $(13, 8)$ for weak Schur templates ([scripts/shift_bound.py](scripts/shift_bound.py), [scripts/weak_bound.py](scripts/weak_bound.py), [scripts/weak_ends.py](scripts/weak_ends.py)).
4. **Alternative witnesses:** Zero-conflict colorings of length $S(8) = 5845$, $S(10) = 62{,}373$, and $\mathrm{WS}(9) = 23{,}382$ in [certificates/](certificates/). No lower bound exceeds existing records.

## Verification

Run the bundled check script to validate all Python proofs, saved Lean and C++ verification logs, witness files, and LaTeX syntax (writes `verification_report.json`):

```bash
python3 -B verify_all.py
```

Optional commands:

```bash
# Replay fast C++ checks (WS(5)<=645, WS(6)<=3909, WS(7)<=27396) or sharp checks (~26m on 8 cores)
python3 -B scripts/replay_upper.py --tier fast --both --workers 8
python3 -B scripts/replay_upper.py --tier sharp --both --workers 8 --save-checks

# Replay Lean kernel build (requires elan / Lean v4.36.0)
export PATH="$HOME/.elan/bin:$PATH"
(cd leaps_in_bounds_pr/formal && lake build LeapsInBounds.Proofs.WeakSchurStrictUpperBound)
```

## Layout

- [paper.tex](paper.tex) — Manuscript source (archived in `arxiv_source.tar.gz`).
- [verify_all.py](verify_all.py) — Verification suite producing `verification_report.json`.
- [lean/](lean/) — Kernel-checked Lean 4 proof and notes.
- [leaps_in_bounds_pr/](leaps_in_bounds_pr/) — Clean checkout of `daniel-munro/leaps-in-bounds` (`ca50e0805a58db3c587b2341baa3305013004ddb`) with the new proof file and 10 YAML certificates staged for submission; see [SUBMISSIONS.md](SUBMISSIONS.md).
- [scripts/](scripts/) — Standalone checkers and certificate generator.
- [checks/](checks/) — Saved logs from `check_lean.lean` and C++ solver runs.
- [certificates/](certificates/) — Alternative witness files and freedom masks.
