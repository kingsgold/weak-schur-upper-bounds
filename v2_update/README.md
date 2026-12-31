# Upper bounds for weak Schur numbers by counting translated patterns

Zining Li, Independent Researcher. Version 2.1.0.

A weak Schur coloring forbids a monochromatic sum x + y = z with x < y.
Let B(0) = 2 and B(i) = i B(i-1) + 2. The bounds checked here are:

* WS(k) <= k B(k-1) - 6 for every k >= 5, with WS(5) <= 643.
* If the first four colors are ABCC, where A, B, C are distinct, the
  length is at most k B(k-1) - 8. This restriction is essential.

These are the bounds reported in v2.0.0. This version gives the proof and
an offline replay. It does not determine the exact values for k >= 5.
Lean checks counting lemmas. The two searches and the argument transferring
a finite tree to all k are outside the Lean proof.

## Reproduce

Use Linux x86-64, Python 3.10 or later (standard library), GCC with C++17
and unsigned 128-bit integers, util-linux taskset, and the official Lean
4.36.0 distribution, including leanchecker. Install the tools first;
nothing downloads during verification. From this directory, with the
pinned Lean binaries on PATH, run:

```sh
env -i PATH="$PATH" HOME="$HOME" LC_ALL=C.UTF-8 JOBS=5 python3 -B verify_all.py
```

If using elan, install the version in lean-toolchain before running.
JOBS may be 1 through 5 and defaults to 1. Allow time for a full CPU run:
the program builds all trees twice, then rechecks the Lean imports from
scratch seven times, one module at a time. All build and trace files go to
a new temporary directory. The sources need no write access. Do not run
the helper scripts directly; they expect a scratch layout.

The last two lines are a JSON record prefixed by RESULT and a PASS line.
An interrupted traversal, an unexpected return code or a mismatched trace
fails verification. A live prefix never certifies exclusion.

## What the program checks

Set D = k B(k-1) - N for the length N to be excluded. W counts available
names in a search; it is not an input to the mathematical capacity bound.

| Suite | W | D | Trees | Nodes | Attempts | Deepest live prefix |
|:------|--:|--:|------:|------:|---------:|--------------------:|
| five | 5 | 6 | 28 | 66347 | 201381 | 55 |
| five | 8 | 5 | 51 | 45455 | 181455 | 55 |
| uniform | 62 | 5 | 139 | 115008 | 636149 | 55 |
| abcc | 11 | 6 | 1 | 212 | 1030 | 69 |
| abcc | 11 | 7 | 1 | 2309 | 11954 | 79 |

Counts are per implementation, including the empty root. The two
unrestricted suites compare every attempted prefix in order. The shared
compare.py checks the reserved-rank cover independently of the tree plan.
The abcc suite compares depth-first C++ with breadth-first Python, including
cut labels, then parses the entire tree from the labels. It checks every
short initial segment up to half length among canonical weak colorings
at (2,8) and (3,23), 15 distinct test prefixes in total.

Negative tests break a counting identity, corrupt a coloring, omit a rank
allocation, edit or truncate traces, and remove the ABCC requirement.
A rejected test counts only for its expected failure. The altered coloring
and the false Lean statement must both return nonzero exit status.

The lean directory contains two dependency chains:
Bridge, Interior, Boundary, Echo; and Capacity with Mass and Pivot.
Each module compiles with lean --trust=0 -j1. The verifier checks the
dependencies of all 52 named theorems with #print axioms and replays each
module with leanchecker --fresh -v. Only propext, Classical.choice and
Quot.sound are allowed. No additional Lean library is required.

Code: MIT (LICENSE). Documentation and the paper: CC BY 4.0.
