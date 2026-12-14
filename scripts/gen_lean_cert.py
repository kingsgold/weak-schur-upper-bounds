#!/usr/bin/env python3
"""Deterministic generator and verifier for the finite Lean 4 refutation certificate
proving equality WS(k) = k * B(k - 1) is impossible for all k >= 3.

Uses standard library only. Checks zero unrefuted leaves and emits compact Lean 4
definitions (CostTree / RefuteTree chunks) without native_decide or sorry.
"""

from __future__ import annotations

import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path

LAGS = 10
MAX_LEN = 20


@lru_cache(None)
def tail_cap(forbidden: tuple[int, ...], length: int) -> int:
    for size in range(length, 0, -1):
        for positions in combinations(range(length), size):
            if all(j - i not in forbidden for i, j in combinations(positions, 2)):
                return size
    return 0


def build_min_cost(w: tuple[int, ...], pivots: tuple[tuple[int, int], ...]):
    """Build minimal CostTree certifying cost >= 1, or return (0, None)."""
    n = len(w) - 1

    def matches(y: int) -> bool:
        return all(y - p > n or w[y - p] == c for p, c in pivots)

    start = max(p for p, _ in pivots) + 1
    S = [x for x in range(start, n + 1) if matches(x)]
    if not S:
        return 0, None
    x = S[0]
    missed = True
    for p, _ in pivots:
        y = 2 * x - p
        if not any(p2 < y and y - p2 <= n and w[y - p2] != c2 for p2, c2 in pivots):
            missed = False
            break
    used = {c for _, c in pivots}
    fresh = sorted({w[y - x] for y in S[1:]} - used)
    kids = []
    tot = int(missed)
    for c in fresh:
        sub_v, sub_t = build_min_cost(w, ((x, c),) + pivots)
        if sub_v > 0:
            tot += sub_v
            kids.append((c, sub_t))
    if tot == 0:
        return 0, None
    return tot, (x, missed, kids)


def build_refute_tree(w: tuple[int, ...] = (-1,), lags: int = LAGS, max_len: int = MAX_LEN):
    n = len(w) - 1
    colors = sorted(set(w[1:]))
    for a in colors:
        v, ct = build_min_cost(w, ((0, a),))
        if v >= 1:
            return ("R", a, ct)
    for r in range(1, min(lags, n) + 1):
        a = w[r]
        missed = int(2 * r <= n and w[2 * r] != a)
        hr = w[1 : r + 1].count(a)
        cts = []
        tot = missed
        for b in colors:
            if b == a:
                continue
            v, ct = build_min_cost(w, ((r, b), (0, a)))
            if v > 0:
                tot += v
                cts.append((b, ct))
                if tot >= hr:
                    return ("I", r, cts)
        if tot >= hr:
            return ("I", r, cts)

        forb = tuple(i for i in range(1, r) if w[i] == a)
        tcap = tail_cap(forb, r)
        cts = []
        tot = missed
        for b in colors:
            if b == a:
                continue
            v, ct = build_min_cost(w, ((r, a), (0, b)))
            if v > 0:
                tot += v
                cts.append((b, ct))
                if tot >= tcap:
                    return ("O", r, cts)
        if tot >= tcap:
            return ("O", r, cts)

    x = n + 1
    if x > max_len:
        raise RuntimeError(f"Prefix reached length {n} without refutation")
    banned: dict[int, tuple[int, int]] = {}
    for i in range(1, (x + 1) // 2):
        if w[i] == w[x - i]:
            banned[w[i]] = (i, x - i)
    m = (max(w[1:]) + 1) if n > 0 else 0
    kids = []
    for c in range(m + 1):
        if c in banned:
            i, j = banned[c]
            kids.append(("T", i, j))
        else:
            kids.append(build_refute_tree(w + (c,), lags, max_len))
    return ("B", kids)


def check_cost_tree(w_rev: list[int], n: int, m: int, pivots: list[tuple[int, int]], ct) -> int | None:
    """Pure Python mirror of the Lean 4 CostTree checker."""
    x, missed, children = ct
    if not pivots:
        return None
    max_p = pivots[0][0]
    if not (max_p < x <= n):
        return None

    def get_at(pos: int) -> int:
        # w_rev stores [w[n], ..., w[1]], length n
        return w_rev[n - pos]

    # No earlier candidate in (max_p + 1 .. x - 1) matches pivots
    def matches_w(y: int) -> bool:
        return all(get_at(y - p) == c for p, c in pivots)

    if not matches_w(x):
        return None
    for y in range(max_p + 1, x):
        if matches_w(y):
            return None

    if missed:
        for p, _ in pivots:
            y = 2 * x - p
            if not any(p2 < y and y - p2 <= n and get_at(y - p2) != c2 for p2, c2 in pivots):
                return None

    used = {c for _, c in pivots}
    seen_kids: set[int] = set()
    tot = 1 if missed else 0
    for c, sub_ct in children:
        if c >= m or c in used or c in seen_kids:
            return None
        seen_kids.add(c)
        sub_val = check_cost_tree(w_rev, n, m, [(x, c)] + pivots, sub_ct)
        if sub_val is None:
            return None
        tot += sub_val
    return tot


def max_indep(forb: set[int], xs: list[int]) -> int:
    if not xs:
        return 0
    x = xs[0]
    rest = xs[1:]
    a = max_indep(forb, rest)
    b = 1 + max_indep(forb, [y for y in rest if (y - x) not in forb])
    return max(a, b)


def verify_tree(tree, w_rev: list[int] | None = None, n: int = 0, m: int = 0, stats: Counter | None = None) -> Counter:
    if w_rev is None:
        w_rev = []
    if stats is None:
        stats = Counter()

    def get_at(pos: int) -> int:
        return w_rev[n - pos]

    tag = tree[0]
    stats[tag] += 1
    if tag == "B":
        kids = tree[1]
        if n >= MAX_LEN or len(kids) != m + 1:
            raise AssertionError(f"Bad branch at n={n}, m={m}, len={len(kids)}")
        for c, kid in enumerate(kids):
            next_m = m + 1 if c == m else m
            if kid[0] == "T":
                _, x, y = kid
                if not (c < m and 0 < x < y and x + y == n + 1 and get_at(x) == c and get_at(y) == c):
                    raise AssertionError(f"Bad triple leaf {(x, y)} at n={n}, c={c}")
                stats["T"] += 1
            else:
                verify_tree(kid, [c] + w_rev, n + 1, next_m, stats)
    elif tag == "R":
        _, a, ct = tree
        if a >= m:
            raise AssertionError(f"Root color {a} >= m={m}")
        v = check_cost_tree(w_rev, n, m, [(0, a)], ct)
        if v is None or v < 1:
            raise AssertionError(f"Root cost check failed at n={n}, a={a}: v={v}")
    elif tag == "I":
        _, r, cts = tree
        if not (1 <= r <= n and r <= LAGS):
            raise AssertionError(f"Bad inLag r={r}, n={n}")
        a = get_at(r)
        mr = 1 if (2 * r <= n and get_at(2 * r) != a) else 0
        hr = sum(1 for i in range(1, r + 1) if get_at(i) == a)
        seen: set[int] = set()
        tot = mr
        for b, ct in cts:
            if b >= m or b == a or b in seen:
                raise AssertionError(f"Bad inLag child color b={b}, a={a}, m={m}")
            seen.add(b)
            v = check_cost_tree(w_rev, n, m, [(r, b), (0, a)], ct)
            if v is None:
                raise AssertionError(f"inLag cost tree invalid at n={n}, r={r}, b={b}")
            tot += v
        if tot < hr:
            raise AssertionError(f"inLag budget not exceeded: tot={tot} < hr={hr}")
    elif tag == "O":
        _, r, cts = tree
        if not (1 <= r <= n and r <= LAGS):
            raise AssertionError(f"Bad outLag r={r}, n={n}")
        a = get_at(r)
        mr = 1 if (2 * r <= n and get_at(2 * r) != a) else 0
        forb = {i for i in range(1, r) if get_at(i) == a}
        cap = max_indep(forb, list(range(1, r + 1)))
        seen = set()
        tot = mr
        for b, ct in cts:
            if b >= m or b == a or b in seen:
                raise AssertionError(f"Bad outLag child color b={b}, a={a}, m={m}")
            seen.add(b)
            v = check_cost_tree(w_rev, n, m, [(r, a), (0, b)], ct)
            if v is None:
                raise AssertionError(f"outLag cost tree invalid at n={n}, r={r}, b={b}")
            tot += v
        if tot < cap:
            raise AssertionError(f"outLag budget not exceeded: tot={tot} < cap={cap}")
    else:
        raise AssertionError(f"Unknown node tag: {tag}")
    return stats


def fmt_cost_tree(ct) -> str:
    x, missed, kids = ct
    if not kids and missed:
        return f"cE {x}"
    k_str = ",".join(f"({c},{fmt_cost_tree(sub)})" for c, sub in kids)
    return f"{'c1' if missed else 'c0'} {x} [{k_str}]"


def fmt_refute_tree(tree, indent: int = 0) -> str:
    tag = tree[0]
    if tag == "T":
        return f"rT {tree[1]} {tree[2]}"
    if tag == "R":
        return f"rR {tree[1]} ({fmt_cost_tree(tree[2])})"
    if tag == "I":
        cts_str = ",".join(f"({b},{fmt_cost_tree(ct)})" for b, ct in tree[2])
        return f"rI {tree[1]} [{cts_str}]"
    if tag == "O":
        cts_str = ",".join(f"({b},{fmt_cost_tree(ct)})" for b, ct in tree[2])
        return f"rO {tree[1]} [{cts_str}]"
    if tag == "B":
        items = ",".join(fmt_refute_tree(kid) for kid in tree[1])
        return f"rB [{items}]"
    if tag == "REF":
        return f"rS {tree[1]}"
    raise AssertionError(tag)


def ct_weight(ct) -> int:
    return 1 + sum(ct_weight(sub) for _, sub in ct[2])


def leaf_weight(node) -> int:
    tag = node[0]
    if tag == "T":
        return 1
    if tag == "R":
        return 2 + ct_weight(node[2])
    if tag == "I":
        return 2 + sum(ct_weight(ct) for _, ct in node[2])
    if tag == "O":
        return 2 + (1 << max(0, node[1] - 3)) + sum(ct_weight(ct) for _, ct in node[2])
    raise AssertionError(tag)


def extract_subtrees(tree, weight_limit: int = 160):
    """Bottom-up weight-bounded subtree extraction so every Lean `by decide` stays tiny."""
    chunks: list[tuple[int, list[int], int, int, object]] = []

    def walk(node, w_rev: list[int], n: int, m: int):
        if node[0] != "B":
            return node, leaf_weight(node)
        kids_info = []
        for c, kid in enumerate(node[1]):
            if kid[0] != "B":
                kids_info.append([False, c, kid, leaf_weight(kid), w_rev, n, m])
            else:
                next_m = m + 1 if c == m else m
                sn, sw = walk(kid, [c] + w_rev, n + 1, next_m)
                kids_info.append([True, c, sn, sw, [c] + w_rev, n + 1, next_m])
        while 1 + sum(x[3] for x in kids_info) > weight_limit:
            best = max(
                (i for i, x in enumerate(kids_info) if x[0] and x[3] > 1),
                key=lambda i: kids_info[i][3],
                default=None,
            )
            if best is None:
                break
            _, c, sn, sw, cw, cn, cm = kids_info[best]
            idx = len(chunks)
            chunks.append((idx, cw, cn, cm, sn))
            kids_info[best] = [False, c, ("REF", idx), 1, cw, cn, cm]
        return ("B", [x[2] for x in kids_info]), 1 + sum(x[3] for x in kids_info)

    top, top_w = walk(tree, [], 0, 0)
    return chunks, top, top_w


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true", help="Verify generated certificate without writing files")
    ap.add_argument("--weight-limit", type=int, default=60, help="Max AST weight per Lean chunk")
    ap.add_argument("--emit-lean", type=Path, help="Optional path to write certificate defs + theorems")
    args = ap.parse_args()

    tree = build_refute_tree()
    stats = verify_tree(tree)
    chunks, top, top_w = extract_subtrees(tree, weight_limit=args.weight_limit)
    print(
        f"CERT_OK lags={LAGS} max_len={MAX_LEN} "
        f"branches={stats['B']} triples={stats['T']} roots={stats['R']} in_lags={stats['I']} out_lags={stats['O']} "
        f"chunks={len(chunks)} top_w={top_w}"
    )
    if args.emit_lean:
        n_chunks = len(chunks)

        def fmt_bin_ok(lo: int, hi: int) -> str:
            if hi - lo == 1:
                idx, w_rev, n, m, _ = chunks[lo]
                w_str = "[" + ",".join(map(str, w_rev)) + "]"
                return f"((id=={idx})&&(w=={w_str})&&(n=={n})&&(m=={m}))"
            mid = (lo + hi) // 2
            return f"(cond (Nat.blt id {mid}) {fmt_bin_ok(lo, mid)} {fmt_bin_ok(mid, hi)})"

        def emit_bin_term(lo: int, hi: int) -> str:
            if hi - lo == 1:
                idx = chunks[lo][0]
                return f"L h h{idx} rfl"
            mid = (lo + hi) // 2
            return f"okSplit h (fun h=>{emit_bin_term(mid, hi)}) (fun h=>{emit_bin_term(lo, mid)})"

        lines = [
            "/-! ### Embedded finite refutation certificate (generated by gen_lean_cert.py) -/",
            "",
            "private abbrev cE (x : ℕ) : CostTree := .mk x true []",
            "private abbrev c0 (x : ℕ) (k : List (ℕ × CostTree)) : CostTree := .mk x false k",
            "private abbrev c1 (x : ℕ) (k : List (ℕ × CostTree)) : CostTree := .mk x true k",
            "private abbrev rB (k : List RefuteTree) : RefuteTree := .branch k",
            "private abbrev rT (x y : ℕ) : RefuteTree := .triple x y",
            "private abbrev rR (a : ℕ) (c : CostTree) : RefuteTree := .rootFail a c",
            "private abbrev rI (r : ℕ) (c : List (ℕ × CostTree)) : RefuteTree := .inLagFail r c",
            "private abbrev rO (r : ℕ) (c : List (ℕ × CostTree)) : RefuteTree := .outLagFail r c",
            "private abbrev rS (i : ℕ) : RefuteTree := .sub i",
            "",
            "private def okRootSub (id : ℕ) (w : List ℕ) (n m : ℕ) : Bool :=",
            "  " + fmt_bin_ok(0, n_chunks),
            "",
            "private def okPrefix (bound id : ℕ) (w : List ℕ) (n m : ℕ) : Bool :=",
            "  Nat.blt id bound && okRootSub id w n m",
            "",
        ]
        for idx, w_rev, n, m, node in chunks:
            w_str = "[" + ",".join(map(str, w_rev)) + "]"
            lines.append(f"private def s{idx} : RefuteTree := {fmt_refute_tree(node)}")
            lines.append(
                f"private theorem h{idx} : checkRefute (okPrefix {idx}) {w_str} {n} {m} s{idx} = true := by decide"
            )
        lines.extend([
            "",
            f"private def rootTree : RefuteTree := {fmt_refute_tree(top)}",
            f"private theorem h_root : checkRefute (okPrefix {n_chunks}) [] 0 0 rootTree = true := by decide",
            "",
            "private theorem okSplit {b l r : Bool} (h : cond b l r = true)",
            "    (hf : r = true → False) (ht : l = true → False) : False := by",
            "  cases b",
            "  · exact hf h",
            "  · exact ht h",
            "",
            "private theorem okLeaf {k : ℕ} {χ : ℕ → Fin k} {bound id n m : ℕ} {w : List ℕ} {φ : ℕ → Fin k}",
            "    (hk : 3 ≤ k) (H : ¬ HasWeakMonoSum k (k * B (k - 1)) χ)",
            "    (ih : ∀ b < bound, ∀ j w' n' m', okPrefix b j w' n' m' = true → ∀ φ', MatchesWord w' n' m' φ' χ → False)",
            "    (hid : id < bound) (hMW : MatchesWord w n m φ χ)",
            "    {idx n0 m0 : ℕ} {w0 : List ℕ} {t : RefuteTree}",
            "    (hok : ((id == idx) && (w == w0) && (n == n0) && (m == m0)) = true)",
            "    (hsub : checkRefute (okPrefix idx) w0 n0 m0 t = true)",
            "    (hn : Nat.ble n0 20 = true) : False := by",
            "  simp only [Bool.and_eq_true, beq_iff_eq] at hok",
            "  rcases hok with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩",
            "  exact checkRefute_sound_aux hk H (fun j w' n' m' h => ih id hid j w' n' m' h)",
            "    (refuteSize t) t (le_refl _) _ n m φ (Nat.ble_eq ▸ hn) hMW hsub",
            "",
            "private theorem h_okSub_sound {k : ℕ} (hk : 3 ≤ k) {χ : ℕ → Fin k}",
            "    (H : ¬ HasWeakMonoSum k (k * B (k - 1)) χ) :",
            f"    ∀ id w n m, okPrefix {n_chunks} id w n m = true → ∀ φ, MatchesWord w n m φ χ → False := by",
            f"  suffices hmain : ∀ bound id w n m, okPrefix bound id w n m = true → ∀ φ, MatchesWord w n m φ χ → False from",
            f"    hmain {n_chunks}",
            "  intro bound",
            "  induction bound using Nat.strong_induction_on with",
            "  | ind bound ih =>",
            "    intro id w n m hok φ hMW",
            "    simp only [okPrefix, Bool.and_eq_true, Nat.blt_eq] at hok",
            "    obtain ⟨hid_lt, h⟩ := hok",
            "    let L := @okLeaf k χ bound id n m w φ hk H ih hid_lt hMW",
            "    dsimp only [okRootSub] at h",
            "    exact " + emit_bin_term(0, n_chunks),
        ])
        args.emit_lean.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
