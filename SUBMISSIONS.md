# Publication & Submission Status

## 1. Release Repository & Archival DOI

- **Repository:** <https://github.com/kingsgold/weak-schur-upper-bounds>
- **Author:** Zining Li (`kingsgold`, Independent Researcher)
- **GitHub Actions CI:** `.github/workflows/ci.yml` runs `python3 -B verify_all.py` on every push and compiles [paper.tex](paper.tex) to `paper.pdf` with `pdflatex`.
- **Zenodo DOI:** Connect `kingsgold/weak-schur-upper-bounds` in Zenodo (GitHub integration) and publish release `v1.0.1` (with compiled `paper.pdf` and `arxiv_source.tar.gz` attached) to mint a permanent archival DOI.

## 2. Leaps in Bounds (`daniel-munro/leaps-in-bounds`)

- **Pull Request:** <https://github.com/daniel-munro/leaps-in-bounds/pull/522> (`open`)
- **Submitted files (11):**
  - `formal/LeapsInBounds/Proofs/WeakSchurStrictUpperBound.lean` (`2,782` lines, `313,572` bytes; within `500,000`-byte `MAX_EVIDENCE_BYTES`)
  - `certificates/weak-schur/weak-schur-{5..14}-upper-*.yml` (10 certificates: `649` through `473950329607`, `submitted_by: {github: kingsgold, name: Zining Li}`)
- **Local kernel audit ([checks/lean_check.txt](checks/lean_check.txt)):** `lake build LeapsInBounds.Proofs.WeakSchurStrictUpperBound` and `scripts/check_lean.lean` return `{}` (`rc=0`) across all 10 certificates using only standard axioms `[propext, Classical.choice, Quot.sound]` (`zero sorry`, `zero native_decide`).

## 3. Sharp C++ Bounds (`WS(5) <= 644`, `WS(6) <= 3908`, `WS(7) <= 27396`)

Verified independently by [scripts/deficit.cpp](scripts/deficit.cpp) and [scripts/joint.cpp](scripts/joint.cpp) in [checks/sharp_deficit.txt](checks/sharp_deficit.txt) and [checks/sharp_joint.txt](checks/sharp_joint.txt):
- `WS(5) <= 644`: `H=270, lags=8, D=5, 126 vectors, 279,755,466 nodes, deepest=119`
- `WS(6) <= 3908`: `H=410, lags=9, D=3, 56 vectors, 214,704,688 nodes, deepest=203`
- `WS(7) <= 27396`: `H=690, lags=10, D=1, 7 vectors, 6,406,193 nodes, deepest=319`

These use finite C++ prefix searches rather than Lean formalization, so they are published in the companion repository and paper rather than the Lean PR.

## 4. arXiv Preprint Preparation

- Source tarball: [arxiv_source.tar.gz](arxiv_source.tar.gz) (contains [paper.tex](paper.tex), author `Zining Li`, Independent Researcher).
- Plain-text abstract & metadata: [ARXIV_ABSTRACT.txt](ARXIV_ABSTRACT.txt) (`math.CO`, cross-list `cs.LO`, MSC `05D10, 11B75, 68R05, 68V15`).
