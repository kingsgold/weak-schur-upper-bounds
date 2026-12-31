# Weak Schur Number Upper Bounds (v2.0: WS(k) <= k*B(k-1) - 6 for all k>=5 & ABCC -8 Lean 4.36.0)

**Author:** Zining Li (`Independent Researcher`, GitHub: `@kingsgold`)  
**Target Repository:** <https://github.com/kingsgold/weak-schur-upper-bounds>  
**Release:** `v2.0.0` (`2026-12-31`)  
**License:** MIT (code) / CC-BY-4.0 (documentation and certificates)  

## Summary of Verified Results

Version 2.0.0 upgrade adding audited `r60_codex`–`r62_codex` results:
- **WS(k) <= k*B(k-1) - 6 = B(k) - 8 for all k >= 5** (`r60`/`r61`, including `WS(5) <= 643`, `WS(6) <= 3,906`, `WS(7) <= 27,392`, `WS(8) <= 219,194`).
- **ABCC prefix exclusion (`r62_codex`)**: for all `k >= 5`, any weak-sum-free coloring starting with `ABCC` (A, B, C distinct) has length at most `k*B(k-1) - 8` (642 for k=5, 3,904 for k=6), verified by two independent C++/Python tree replays (12,984 edges byte-identical), a third structural checker, 15 true-prefix non-pruning controls, and 13 pure-Init Lean 4.36.0 theorems (`Capacity`, `Mass`, `Pivot`).

## Honest Scope & Open Boundaries

Unconditional WS(k) upper bound remains k*B(k-1) - 6; other length-4 prefixes for D=6/7 remain open.

## Hygiene & Cold-Audit Record

- Packaged clean source/certificate files: `47` (184,737 bytes uncompressed; `6` `.lean` files scanned).
- Privacy/internal-path hits: `0` | Compiled binary hits: `0` | Forbidden Lean token hits (`sorry`/`admit`/`native_decide`/`axiom`): `0`.
- Local standalone check on staged bundle: `SYNTAX_AND_JSON_PASS` (`py_checked=21 err=0, json_checked=0 err=0; upstream cold audit receipts all_passed=True.`).
- Lean 4.36.0 / 4.37.1 proofs were previously cold-checked with `lean --trust=0` / `leanchecker -v` in isolated single-core verification runs.

## Reproduction

Inspect the per-round subdirectories included here and run their included verification scripts (Python 3 / C++17 / Lean 4.36.0+ as applicable). No proprietary datasets, internal paths, pre-built binaries, or external API keys are required.
