# Submission Notes

Confirm author names, GitHub handles, and repository URLs before pushing or opening external pull requests.

## 1. Leaps in Bounds (`daniel-munro/leaps-in-bounds`)

Staged locally in [leaps_in_bounds_pr/](leaps_in_bounds_pr/) at upstream commit `ca50e0805a58db3c587b2341baa3305013004ddb` with zero modifications to tracked upstream files:

- `formal/LeapsInBounds/Proofs/WeakSchurStrictUpperBound.lean`
- `certificates/weak-schur/weak-schur-{5..14}-upper-*.yml` (10 files: `649` through `473950329607`)

Before opening a PR:
1. Replace `submitted_by: TODO-github-handle` in all 10 YAML files with your alternate GitHub handle.
2. Verify each YAML + Lean module pair stays under `MAX_EVIDENCE_BYTES = 500,000` (check `scripts/check_certificates.py`).
3. Re-run `lake build LeapsInBounds.Proofs.WeakSchurStrictUpperBound` and `scripts/check_lean.lean` (logged in [checks/lean_check.txt](checks/lean_check.txt)).

## 2. Sharp C++ Bounds (`WS(5) <= 644`, `WS(6) <= 3908`, `WS(7) <= 27396`)

Verified independently by [scripts/deficit.cpp](scripts/deficit.cpp) and [scripts/joint.cpp](scripts/joint.cpp) in [checks/sharp_deficit.txt](checks/sharp_deficit.txt) and [checks/sharp_joint.txt](checks/sharp_joint.txt):
- `WS(5) <= 644`: `H=270, lags=8, D=5, 126 vectors, 279,755,466 nodes, deepest=119`
- `WS(6) <= 3908`: `H=410, lags=9, D=3, 56 vectors, 214,704,688 nodes, deepest=203`
- `WS(7) <= 27396`: `H=690, lags=10, D=1, 7 vectors, 6,406,193 nodes, deepest=319`

These use finite C++ prefix searches rather than Lean formalization, so they are separated from the Lean YAML submission.

## 3. arXiv Upload

Before uploading `arxiv_source.tar.gz`:
1. Author attribution (`Zining Li`, Independent Researcher) and date (`December 14, 2026`) are set in [paper.tex](paper.tex); compile with `pdflatex` on a TeX-equipped machine (e.g., MacBook) to verify PDF layout.
2. Plain-text abstract and metadata are ready in [ARXIV_ABSTRACT.txt](ARXIV_ABSTRACT.txt) (`math.CO`, cross-list `cs.LO`, MSC `05D10, 11B75, 68R05, 68V15`).
