# Strict Weak Schur Upper Bounds and Optimal Two-Color Shifted Templates

Companion code, Lean 4 formalization, and verification artifacts for [paper.tex](paper.tex) (Zining Li, 2026; compiled PDF available on the GitHub Releases page).

## Summary of Results

1. **General strict upper bound (Lean 4):** $\mathrm{WS}(k) \le k\,B_{k-1} - 1 = 2\lfloor e\,k!\rfloor - 3$ for all $k \ge 3$ ($B_0 = 2$, $B_f = f\,B_{f-1} + 2$). Formalized in [lean/WeakSchurStrictUpperBound.lean](lean/WeakSchurStrictUpperBound.lean) and submitted as [daniel-munro/leaps-in-bounds PR #522](https://github.com/daniel-munro/leaps-in-bounds/pull/522), lowering every weak Schur upper bound for $5 \le k \le 14$ by $1$ relative to commit `ca50e0805a58`.
2. **Sharp upper bounds (`k = 5, 6, 7`):** Exhaustive prefix propagation in [scripts/deficit.cpp](scripts/deficit.cpp) and [scripts/joint.cpp](scripts/joint.cpp) yields $\mathrm{WS}(5) \le 644$, $\mathrm{WS}(6) \le 3908$, and $\mathrm{WS}(7) \le 27{,}396$, with matching node counts and deepest prefix lengths across both implementations.
3. **Shifted-template limits:** With two new colors and arbitrary integer bulk shifts ($p \ge 10h + 100$), optimal `(width, tail)` is $(10, 2)$ for strong Schur templates and $(13, 8)$ for weak Schur templates ([scripts/shift_bound.py](scripts/shift_bound.py), [scripts/weak_bound.py](scripts/weak_bound.py), [scripts/weak_ends.py](scripts/weak_ends.py)).
4. **Alternative witnesses:** Zero-conflict colorings of length $S(8) = 5845$, $S(10) = 62{,}373$, and $\mathrm{WS}(9) = 23{,}382$ in [certificates/](certificates/). No lower bound exceeds existing records.

## Verification

Run the bundled verification suite (validates all Python proofs, saved Lean and C++ verification logs, live `WS(2)=8` C++ controls, witness files, and LaTeX syntax; writes `verification_report.json`):

```bash
python3 -B verify_all.py
```

Optional re-verification commands:

```bash
# Replay fast C++ checks (WS(5)<=645, WS(6)<=3909, WS(7)<=27396) or sharp checks (~26m on 8 cores)
python3 -B scripts/replay_upper.py --tier fast --both --workers 8
python3 -B scripts/replay_upper.py --tier sharp --both --workers 8 --save-checks

# Replay Lean 4 kernel build inside daniel-munro/leaps-in-bounds (commit ca50e0805a58 or PR #522, Lean v4.36.0)
git clone https://github.com/daniel-munro/leaps-in-bounds.git
cd leaps-in-bounds && git checkout ca50e0805a58db3c587b2341baa3305013004ddb
cp ../lean/WeakSchurStrictUpperBound.lean formal/LeapsInBounds/Proofs/
(cd formal && lake build LeapsInBounds.Proofs.WeakSchurStrictUpperBound)
```

## Layout

- [paper.tex](paper.tex) — Manuscript source (arXiv source archive in [arxiv_source.tar.gz](arxiv_source.tar.gz)).
- [ARXIV_ABSTRACT.txt](ARXIV_ABSTRACT.txt) — Plain-text abstract and subject metadata.
- [verify_all.py](verify_all.py) — Standalone verification suite producing [verification_report.json](verification_report.json).
- [lean/](lean/) — Kernel-checked Lean 4 proof and documentation.
- [scripts/](scripts/) — Standalone Python/C++ checkers and certificate generator.
- [checks/](checks/) — Saved logs from `check_lean.lean` and C++ solver runs.
- [certificates/](certificates/) — Alternative witness files and freedom masks.
- [SUBMISSIONS.md](SUBMISSIONS.md) — Publication tracking and submission notes.
- [CITATION.cff](CITATION.cff) — Citation metadata.

## Release v2.0.0

Weak Schur upper bounds r60_codex-r62_codex (Lean 4.36.0). Added verified extension artifacts under `v2_update/` while preserving all earlier release files unchanged.
See [`v2_update/README.md`](v2_update/README.md) for verification instructions and exact bounds.
