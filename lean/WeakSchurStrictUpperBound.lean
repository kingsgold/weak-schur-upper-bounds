module

public import LeapsInBounds.Statements.Schur
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Strict upper bound on weak Schur numbers

Let `B 0 = 2` and `B (f + 1) = (f + 1) * B f + 2`. For every `k ≥ 3`,
`WS(k) ≤ k * B (k - 1) - 1 = 2 * ⌊e * k!⌋ - 3`, strictly improving on
`k * B (k - 1)`. This yields improved upper bounds for `5 ≤ k ≤ 14`:
`weakUpper_5_649`, ..., `weakUpper_14_473950329607`.

## Method

We generalize the translated-pattern bound by dropping the inter-pivot
condition `(c)` (uniqueness of the exception now follows from color
distinctness on `(2 * p - q) - q' = (2 * p - q') - q`), track deficits when
exceptions are absent or seen to fail, enforce two-sided short-lag budgets at
lags `1 ≤ r ≤ 10`, and refute `N = k * B (k - 1)` across all `k ≥ 3` via a
finite 20-prefix tree verified in the Lean kernel (`decide`, no `native_decide`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.WeakSchurStrictUpperBound

open Schur

/-- The sequence `B`: `B 0 = 2`, `B (f + 1) = (f + 1) * B f + 2`. -/
def B : ℕ → ℕ
  | 0 => 2
  | f + 1 => (f + 1) * B f + 2

theorem B_zero : B 0 = 2 := rfl

theorem B_succ (f : ℕ) : B (f + 1) = (f + 1) * B f + 2 := rfl

theorem B_ge_10 : ∀ f ≥ 2, 10 ≤ B f := by
  intro f hf
  induction f with
  | zero => omega
  | succ f ih =>
    rcases Nat.eq_or_lt_of_le hf with h2 | hgt
    · rw [← h2]; decide
    · have ihf : 10 ≤ B f := ih (by omega)
      rw [B_succ]
      have hmul : 1 * 10 ≤ (f + 1) * B f := Nat.mul_le_mul (by omega) ihf
      omega

theorem N_ge_30 {k : ℕ} (hk : 3 ≤ k) : 30 ≤ k * B (k - 1) := by
  have hB : 10 ≤ B (k - 1) := B_ge_10 (k - 1) (by omega)
  have hmul : 3 * 10 ≤ k * B (k - 1) := Nat.mul_le_mul hk hB
  omega

/-! ### Basic weak Schur equality -/

theorem eq_of_same_color {k N : ℕ} {χ : ℕ → Fin k} (H : ¬ HasWeakMonoSum k N χ)
    {x y : ℕ} {c : Fin k} (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ N)
    (cx : χ x = c) (cy : χ y = c) (cxy : χ (x + y) = c) : x = y := by
  rcases Nat.lt_trichotomy x y with h | h | h
  · exact absurd ⟨x, y, hx, h, hxy, cx.trans cy.symm, cxy.trans cx.symm⟩ H
  · exact h
  · refine absurd ⟨y, x, hy, h, by omega, cy.trans cx.symm, ?_⟩ H
    rw [Nat.add_comm]
    exact cxy.trans cy.symm

/-! ### Generalized translated patterns (without hypothesis (c)) -/

/-- The support of a pattern `P` (pairs `(pivot, color)`) within `1, …, N`. -/
def patSet {k : ℕ} (N : ℕ) (χ : ℕ → Fin k) (P : List (ℕ × Fin k)) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun s => ∀ pc ∈ P, pc.1 < s ∧ χ (s - pc.1) = pc.2)

/-- The finite set of colors used by a pattern `P`. -/
def patColors {k : ℕ} (P : List (ℕ × Fin k)) : Finset (Fin k) :=
  (P.map Prod.snd).toFinset

theorem mem_patColors {k : ℕ} {P : List (ℕ × Fin k)} {c : Fin k} :
    c ∈ patColors P ↔ ∃ p : ℕ, (p, c) ∈ P := by
  simp [patColors]

theorem card_patColors {k : ℕ} {P : List (ℕ × Fin k)} (hnd : (P.map Prod.snd).Nodup) :
    (patColors P).card = P.length := by
  rw [patColors, List.toFinset_card_of_nodup hnd, List.length_map]

theorem mem_patSet_unique_pivot {k : ℕ} {P : List (ℕ × Fin k)}
    (hnd : (P.map Prod.snd).Nodup) {q q' : ℕ} {c : Fin k}
    (hq : (q, c) ∈ P) (hq' : (q', c) ∈ P) : q = q' := by
  induction P with
  | nil => cases hq
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hq with h1 | h1
    · rcases List.mem_cons.1 hq' with h2 | h2
      · exact congrArg Prod.fst (h1.trans h2.symm)
      · exfalso
        have hhd : hd.2 = c := congrArg Prod.snd h1.symm
        rw [hhd] at hnd
        exact hnd.1 (List.mem_map.2 ⟨(q', c), h2, rfl⟩)
    · rcases List.mem_cons.1 hq' with h2 | h2
      · exfalso
        have hhd : hd.2 = c := congrArg Prod.snd h2.symm
        rw [hhd] at hnd
        exact hnd.1 (List.mem_map.2 ⟨(q, c), h1, rfl⟩)
      · exact ih hnd.2 h1 h2

theorem pat_lemmaA {k N : ℕ} {χ : ℕ → Fin k} (H : ¬ HasWeakMonoSum k N χ)
    {P : List (ℕ × Fin k)} {p s q : ℕ} {c : Fin k}
    (hp : p ∈ patSet N χ P) (hs : s ∈ patSet N χ P) (hps : p < s)
    (hqc : (q, c) ∈ P) (hcol : χ (s - p) = c) : s - p = p - q := by
  simp only [patSet, Finset.mem_filter, Finset.mem_Icc] at hp hs
  obtain ⟨hp_q, hp_c⟩ := hp.2 (q, c) hqc
  obtain ⟨hs_q, hs_c⟩ := hs.2 (q, c) hqc
  have heq : (p - q) + (s - p) = s - q := by omega
  have h := eq_of_same_color H (x := p - q) (y := s - p) (by omega) (by omega)
    (by omega) hp_c hcol (by rw [heq]; exact hs_c)
  exact h.symm

theorem pat_lemmaC {k N : ℕ} {χ : ℕ → Fin k} (H : ¬ HasWeakMonoSum k N χ)
    {P : List (ℕ × Fin k)} (hnd : (P.map Prod.snd).Nodup)
    {p : ℕ} (hp : p ∈ patSet N χ P) :
    ((patSet N χ P).filter (fun s => p < s ∧ χ (s - p) ∈ patColors P)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro s hs s' hs'
  rw [Finset.mem_filter] at hs hs'
  obtain ⟨hsS, hps, hcs⟩ := hs
  obtain ⟨hsS', hps', hcs'⟩ := hs'
  rw [mem_patColors] at hcs hcs'
  obtain ⟨q, hqc⟩ := hcs
  obtain ⟨q', hqc'⟩ := hcs'
  have eA := pat_lemmaA H hp hsS hps hqc rfl
  have eA' := pat_lemmaA H hp hsS' hps' hqc' rfl
  have hs_all := (Finset.mem_filter.1 hsS).2
  have hs'_all := (Finset.mem_filter.1 hsS').2
  obtain ⟨hq_p, _⟩ := (Finset.mem_filter.1 hp).2 (q, χ (s - p)) hqc
  obtain ⟨hq'_p, _⟩ := (Finset.mem_filter.1 hp).2 (q', χ (s' - p)) hqc'
  obtain ⟨hq'_s, hc_sq'⟩ := hs_all (q', χ (s' - p)) hqc'
  obtain ⟨hq_s', hc_s'q⟩ := hs'_all (q, χ (s - p)) hqc
  have hdiff : s - q' = s' - q := by omega
  have hcol_eq : χ (s - p) = χ (s' - p) := by
    have ha : χ (s - q') = χ (s' - p) := hc_sq'
    have hb : χ (s' - q) = χ (s - p) := hc_s'q
    rw [← hb, ← hdiff, ha]
  rw [hcol_eq] at hqc
  have hqq' : q = q' := mem_patSet_unique_pivot hnd hqc hqc'
  omega

theorem pat_descent {k N : ℕ} {χ : ℕ → Fin k}
    {P : List (ℕ × Fin k)} {p : ℕ} {c : Fin k}
    (_hp : p ∈ patSet N χ P) :
    patSet N χ ((p, c) :: P) = (patSet N χ P).filter (fun s => p < s ∧ χ (s - p) = c) := by
  ext s
  simp only [patSet, Finset.mem_filter, Finset.mem_Icc, List.mem_cons]
  constructor
  · rintro ⟨hsIcc, hall⟩
    refine ⟨⟨hsIcc, fun pc hpc => hall pc (Or.inr hpc)⟩, hall (p, c) (Or.inl rfl)⟩
  · rintro ⟨⟨hsIcc, hall⟩, hps, hcol⟩
    refine ⟨hsIcc, fun pc hpc => ?_⟩
    rcases hpc with rfl | hpc
    · exact ⟨hps, hcol⟩
    · exact hall pc hpc

theorem pat_card_split {k N : ℕ} (χ : ℕ → Fin k) (P : List (ℕ × Fin k)) (p : ℕ)
    (hmin : ∀ s ∈ patSet N χ P, p ≤ s) (hp : p ∈ patSet N χ P) :
    (patSet N χ P).card ≤ 1 + ((patSet N χ P).filter (fun s => p < s ∧ χ (s - p) ∈ patColors P)).card +
      ∑ c ∈ (patColors P)ᶜ, (patSet N χ ((p, c) :: P)).card := by
  have hsub : patSet N χ P ⊆ ({p} ∪ (patSet N χ P).filter (fun s => p < s ∧ χ (s - p) ∈ patColors P)) ∪
      (patColors P)ᶜ.biUnion (fun c => patSet N χ ((p, c) :: P)) := by
    intro s hs
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_biUnion]
    rcases Nat.eq_or_lt_of_le (hmin s hs) with h | h
    · exact Or.inl (Or.inl h.symm)
    · by_cases hU : χ (s - p) ∈ patColors P
      · exact Or.inl (Or.inr ⟨hs, h, hU⟩)
      · refine Or.inr ⟨χ (s - p), Finset.mem_compl.2 hU, ?_⟩
        rw [pat_descent hp, Finset.mem_filter]
        exact ⟨hs, h, rfl⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_union_le _ _).trans ?_
  refine Nat.add_le_add ((Finset.card_union_le _ _).trans ?_) Finset.card_biUnion_le
  rw [Finset.card_singleton]

theorem pat_card_le {k N : ℕ} {χ : ℕ → Fin k} (H : ¬ HasWeakMonoSum k N χ) :
    ∀ (f : ℕ) (P : List (ℕ × Fin k)), P ≠ [] → (P.map Prod.snd).Nodup →
      P.length + f = k → (patSet N χ P).card ≤ B f := by
  intro f
  induction f with
  | zero =>
    intro P _hPne hnd hlen
    rcases (patSet N χ P).eq_empty_or_nonempty with hE | hS
    · rw [hE, Finset.card_empty]; exact Nat.zero_le _
    · have hp := (patSet N χ P).min'_mem hS
      have hd := pat_card_split χ P ((patSet N χ P).min' hS) (fun s hs => (patSet N χ P).min'_le s hs) hp
      have hC := pat_lemmaC H hnd hp
      have hcpl : (patColors P)ᶜ = ∅ := by
        rw [← Finset.card_eq_zero, Finset.card_compl, Fintype.card_fin, card_patColors hnd]
        omega
      rw [hcpl, Finset.sum_empty] at hd
      rw [B_zero]
      omega
  | succ f ih =>
    intro P hPne hnd hlen
    rcases (patSet N χ P).eq_empty_or_nonempty with hE | hS
    · rw [hE, Finset.card_empty]; exact Nat.zero_le _
    · let p := (patSet N χ P).min' hS
      have hp : p ∈ patSet N χ P := (patSet N χ P).min'_mem hS
      have hd := pat_card_split χ P p (fun s hs => (patSet N χ P).min'_le s hs) hp
      have hC := pat_lemmaC H hnd hp
      have hcpl_card : (patColors P)ᶜ.card = f + 1 := by
        rw [Finset.card_compl, Fintype.card_fin, card_patColors hnd]
        omega
      have hterm : ∀ c ∈ (patColors P)ᶜ, (patSet N χ ((p, c) :: P)).card ≤ B f := by
        intro c hc
        rw [Finset.mem_compl] at hc
        have hnd' : (((p, c) :: P).map Prod.snd).Nodup := by
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, hnd⟩
          simpa [patColors] using hc
        exact ih ((p, c) :: P) (List.cons_ne_nil _ _) hnd' (by simp; omega)
      have hsum : ∑ c ∈ (patColors P)ᶜ, (patSet N χ ((p, c) :: P)).card ≤ (f + 1) * B f :=
        calc ∑ c ∈ (patColors P)ᶜ, (patSet N χ ((p, c) :: P)).card
            ≤ ∑ _c ∈ (patColors P)ᶜ, B f := Finset.sum_le_sum hterm
          _ = (patColors P)ᶜ.card * B f := Finset.sum_const_nat (fun _ _ => rfl)
          _ = (f + 1) * B f := by rw [hcpl_card]
      rw [B_succ]
      omega

theorem pat_step_bound {k N : ℕ} {χ : ℕ → Fin k} (H : ¬ HasWeakMonoSum k N χ)
    {P : List (ℕ × Fin k)} (_hPne : P ≠ []) (hnd : (P.map Prod.snd).Nodup)
    {hS : (patSet N χ P).Nonempty} (hm : ℕ) (hm1 : hm ≤ 1)
    (hmMiss : hm = 1 → ∀ pc ∈ P, 2 * (patSet N χ P).min' hS - pc.1 ∉ patSet N χ P)
    (costFn : Fin k → ℕ)
    (hKids : ∀ c ∈ (patColors P)ᶜ,
      (patSet N χ (((patSet N χ P).min' hS, c) :: P)).card + costFn c ≤ B (k - P.length - 1))
    (hlen : P.length ≤ k) :
    (patSet N χ P).card + (hm + ∑ c ∈ (patColors P)ᶜ, costFn c) ≤ B (k - P.length) := by
  let p := (patSet N χ P).min' hS
  have hp : p ∈ patSet N χ P := (patSet N χ P).min'_mem hS
  have hd := pat_card_split χ P p (fun s hs => (patSet N χ P).min'_le s hs) hp
  have hExc : ((patSet N χ P).filter (fun s => p < s ∧ χ (s - p) ∈ patColors P)).card + hm ≤ 1 := by
    rcases Nat.eq_or_lt_of_le hm1 with h0 | hlt
    · have hEmpty : (patSet N χ P).filter (fun s => p < s ∧ χ (s - p) ∈ patColors P) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro s hs
        rw [Finset.mem_filter] at hs
        obtain ⟨hsS, hps, hcs⟩ := hs
        rw [mem_patColors] at hcs
        obtain ⟨q, hqc⟩ := hcs
        have eA := pat_lemmaA H hp hsS hps hqc rfl
        have hs_eq : s = 2 * p - q := by
          obtain ⟨hq_p, _⟩ := (Finset.mem_filter.1 hp).2 (q, χ (s - p)) hqc
          omega
        exact hmMiss h0 (q, χ (s - p)) hqc (hs_eq ▸ hsS)
      rw [hEmpty, Finset.card_empty]
      omega
    · have : hm = 0 := by omega
      have hC := pat_lemmaC H hnd hp
      omega
  rcases Nat.eq_or_lt_of_le hlen with heq | hlt
  · have hcpl : (patColors P)ᶜ = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_compl, Fintype.card_fin, card_patColors hnd]
      omega
    rw [hcpl, Finset.sum_empty] at hd ⊢
    rw [show k - P.length = 0 by omega, B_zero]
    omega
  · obtain ⟨f, hf⟩ : ∃ f, k - P.length = f + 1 := ⟨k - P.length - 1, by omega⟩
    have hf1 : k - P.length - 1 = f := by omega
    have hcpl_card : (patColors P)ᶜ.card = f + 1 := by
      rw [Finset.card_compl, Fintype.card_fin, card_patColors hnd]
      omega
    have hsum : ∑ c ∈ (patColors P)ᶜ, ((patSet N χ ((p, c) :: P)).card + costFn c) ≤ (f + 1) * B f :=
      calc ∑ c ∈ (patColors P)ᶜ, ((patSet N χ ((p, c) :: P)).card + costFn c)
          ≤ ∑ _c ∈ (patColors P)ᶜ, B f := Finset.sum_le_sum (fun c hc => hf1 ▸ hKids c hc)
        _ = (patColors P)ᶜ.card * B f := Finset.sum_const_nat (fun _ _ => rfl)
        _ = (f + 1) * B f := by rw [hcpl_card]
    rw [Finset.sum_add_distrib] at hsum
    rw [hf, B_succ]
    omega

/-! ### Equality roots and two-sided lag budgets -/

theorem patSet_singleton {k N : ℕ} (χ : ℕ → Fin k) (c : Fin k) :
    patSet N χ [(0, c)] = (Finset.Icc 1 N).filter (fun s => χ s = c) := by
  ext s
  simp only [patSet, Finset.mem_filter, Finset.mem_Icc, List.mem_singleton]
  constructor
  · rintro ⟨⟨h1, hN⟩, hall⟩
    have h := hall (0, c) rfl
    rw [Nat.sub_zero] at h
    exact ⟨⟨h1, hN⟩, h.2⟩
  · rintro ⟨⟨h1, hN⟩, hcol⟩
    refine ⟨⟨h1, hN⟩, ?_⟩
    rintro ⟨p, d⟩ hpc
    cases hpc
    rw [Nat.sub_zero]
    exact ⟨by omega, hcol⟩

theorem root_card_eq {k : ℕ} (hk : 1 ≤ k) {χ : ℕ → Fin k}
    (H : ¬ HasWeakMonoSum k (k * B (k - 1)) χ) (c : Fin k) :
    (patSet (k * B (k - 1)) χ [(0, c)]).card = B (k - 1) := by
  set N := k * B (k - 1)
  have hle : ∀ d : Fin k, (patSet N χ [(0, d)]).card ≤ B (k - 1) := fun d =>
    pat_card_le H (k - 1) [(0, d)] (List.cons_ne_nil _ _) (by simp) (by simp; omega)
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := χ) (s := Finset.Icc 1 N) (t := (Finset.univ : Finset (Fin k)))
    (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hfib
  have hsum_eq : ∑ d : Fin k, (patSet N χ [(0, d)]).card = N :=
    calc ∑ d : Fin k, (patSet N χ [(0, d)]).card
        = ∑ d : Fin k, ((Finset.Icc 1 N).filter (fun s => χ s = d)).card :=
          Finset.sum_congr rfl fun d _ => by rw [patSet_singleton]
      _ = N := hfib.symm
  have hsum_const : ∑ _d : Fin k, B (k - 1) = N := by
    rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin]
  have hnotlt : ¬ (patSet N χ [(0, c)]).card < B (k - 1) := by
    intro hlt
    have hsum_lt : ∑ d : Fin k, (patSet N χ [(0, d)]).card < ∑ _d : Fin k, B (k - 1) :=
      Finset.sum_lt_sum (fun d _ => hle d) ⟨c, Finset.mem_univ _, hlt⟩
    omega
  have := hle c
  omega

theorem root_cost_zero {k : ℕ} (hk : 1 ≤ k) {χ : ℕ → Fin k}
    (H : ¬ HasWeakMonoSum k (k * B (k - 1)) χ) {c : Fin k} {v : ℕ}
    (h : (patSet (k * B (k - 1)) χ [(0, c)]).card + v ≤ B (k - 1)) : v = 0 := by
  have heq := root_card_eq hk H c
  omega

theorem incoming_lag_budget {k : ℕ} (hk : 3 ≤ k) {χ : ℕ → Fin k}
    (H : ¬ HasWeakMonoSum k (k * B (k - 1)) χ) {r : ℕ} (hr1 : 1 ≤ r) (hr10 : r ≤ 10)
    (costFn : Fin k → ℕ)
    (hKids : ∀ b : Fin k, b ≠ χ r →
      (patSet (k * B (k - 1)) χ [(r, b), (0, χ r)]).card + costFn b ≤ B (k - 2)) :
    (if χ (2 * r) = χ r then 0 else 1) + 1 + ∑ b ∈ ({χ r} : Finset (Fin k))ᶜ, costFn b ≤
      ((Finset.Icc 1 r).filter (fun i => χ i = χ r)).card := by
  let N := k * B (k - 1)
  let a := χ r
  have hN30 : 30 ≤ N := N_ge_30 hk
  have hsub : patSet N χ [(0, a)] ⊆
      ((Finset.Icc 1 r).filter (fun i => χ i = a)) ∪
        ((if χ (2 * r) = a then {2 * r} else ∅) ∪
          (({a} : Finset (Fin k))ᶜ.biUnion (fun b => patSet N χ [(r, b), (0, a)]))) := by
    intro s hs
    rw [patSet_singleton, Finset.mem_filter, Finset.mem_Icc] at hs
    obtain ⟨⟨hs1, hsN⟩, hcol⟩ := hs
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    by_cases hsr : s ≤ r
    · exact Or.inl ⟨⟨hs1, hsr⟩, hcol⟩
    · refine Or.inr ?_
      by_cases hs2r : s = 2 * r
      · apply Or.inl
        subst hs2r
        simp [hcol]
      · refine Or.inr (Finset.mem_biUnion.2 ⟨χ (s - r), ?_, ?_⟩)
        · rw [Finset.mem_compl, Finset.mem_singleton]
          intro hdiff
          have hrem : r + (s - r) = s := by omega
          have heq := eq_of_same_color H (x := r) (y := s - r) (by omega) (by omega)
            (by omega) rfl hdiff (by rw [hrem]; exact hcol)
          omega
        · simp only [patSet, Finset.mem_filter, Finset.mem_Icc, List.mem_cons, List.not_mem_nil,
            or_false]
          refine ⟨⟨hs1, hsN⟩, ?_⟩
          rintro pc (rfl | rfl)
          · exact ⟨by omega, rfl⟩
          · rw [Nat.sub_zero]; exact ⟨by omega, hcol⟩
  have hcard : (patSet N χ [(0, a)]).card ≤
      ((Finset.Icc 1 r).filter (fun i => χ i = a)).card +
        (if χ (2 * r) = a then 1 else 0) +
        ∑ b ∈ ({a} : Finset (Fin k))ᶜ, (patSet N χ [(r, b), (0, a)]).card := by
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    rw [Nat.add_assoc]
    refine Nat.add_le_add_left ((Finset.card_union_le _ _).trans ?_) _
    refine Nat.add_le_add ?_ Finset.card_biUnion_le
    split_ifs <;> simp
  have hsum : ∑ b ∈ ({a} : Finset (Fin k))ᶜ, ((patSet N χ [(r, b), (0, a)]).card + costFn b) ≤
      (k - 1) * B (k - 2) :=
    calc ∑ b ∈ ({a} : Finset (Fin k))ᶜ, ((patSet N χ [(r, b), (0, a)]).card + costFn b)
        ≤ ∑ _b ∈ ({a} : Finset (Fin k))ᶜ, B (k - 2) := Finset.sum_le_sum fun b hb =>
          hKids b (by simpa using hb)
      _ = ({a} : Finset (Fin k))ᶜ.card * B (k - 2) := Finset.sum_const_nat (fun _ _ => rfl)
      _ = (k - 1) * B (k - 2) := by rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  rw [Finset.sum_add_distrib] at hsum
  have hB : B (k - 1) = (k - 1) * B (k - 2) + 2 := by
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    rw [hk1, B_succ, show k - 2 + 1 = k - 1 by omega]
  have hroot : (patSet N χ [(0, a)]).card = (k - 1) * B (k - 2) + 2 := by
    rw [← hB]
    exact root_card_eq (by omega) H a
  change (if χ (2 * r) = a then 0 else 1) + 1 + ∑ b ∈ ({a} : Finset (Fin k))ᶜ, costFn b ≤
    ((Finset.Icc 1 r).filter (fun i => χ i = a)).card
  split_ifs at hcard ⊢ <;> omega

/-- Keep elements `y` of a list with `forb (y - x) = false`. -/
def dropForb (forb : ℕ → Bool) (x : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: ys => if !forb (y - x) then y :: dropForb forb x ys else dropForb forb x ys

theorem dropForb_length (forb : ℕ → Bool) (x : ℕ) (xs : List ℕ) :
    (dropForb forb x xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [dropForb]
  | cons y ys ih =>
    simp only [dropForb]
    split_ifs <;> simp only [List.length_cons] <;> omega

theorem mem_dropForb {forb : ℕ → Bool} {x z : ℕ} {xs : List ℕ} :
    z ∈ xs → !forb (z - x) = true → z ∈ dropForb forb x xs := by
  intro hz hf
  induction xs with
  | nil => cases hz
  | cons y ys ih =>
    simp only [dropForb]
    rcases List.mem_cons.1 hz with rfl | hys
    · split_ifs with hc
      · exact List.mem_cons_self
      · exfalso; exact hc (by simpa using hf)
    · split_ifs
      · exact List.mem_cons_of_mem _ (ih hys)
      · exact ih hys

theorem mem_of_mem_dropForb {forb : ℕ → Bool} {x z : ℕ} {xs : List ℕ} :
    z ∈ dropForb forb x xs → z ∈ xs := by
  intro hz
  induction xs with
  | nil => simp [dropForb] at hz
  | cons y ys ih =>
    simp only [dropForb] at hz
    split_ifs at hz
    · rcases List.mem_cons.1 hz with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hmem)
    · exact List.mem_cons_of_mem _ (ih hz)

theorem pairwise_dropForb {forb : ℕ → Bool} {x : ℕ} {xs : List ℕ}
    (hpw : xs.Pairwise (· < ·)) : (dropForb forb x xs).Pairwise (· < ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons y ys ih =>
    rw [List.pairwise_cons] at hpw
    simp only [dropForb]
    split_ifs
    · rw [List.pairwise_cons]
      exact ⟨fun z hz => hpw.1 z (mem_of_mem_dropForb hz), ih hpw.2⟩
    · exact ih hpw.2

/-- Fuel-indexed structural version of `maxIndep` for fast kernel reduction. -/
def maxIndepAux (forb : ℕ → Bool) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _, [] => 0
  | fuel + 1, x :: xs =>
    max (maxIndepAux forb fuel xs) (1 + maxIndepAux forb fuel (dropForb forb x xs))

/-- Maximum size of a subset of `L` with no pair `i < j` having `forb (j - i) = true`. -/
def maxIndep (forb : ℕ → Bool) (L : List ℕ) : ℕ :=
  maxIndepAux forb L.length L

theorem card_le_maxIndepAux (forb : ℕ → Bool) :
    ∀ (fuel : ℕ) (L : List ℕ) (A : Finset ℕ), L.length ≤ fuel → L.Pairwise (· < ·) →
      (∀ z ∈ A, z ∈ L) → (∀ i ∈ A, ∀ j ∈ A, i < j → forb (j - i) = false) →
      A.card ≤ maxIndepAux forb fuel L := by
  intro fuel
  induction fuel with
  | zero =>
    intro L A hlen _ hsub _
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    have hE : A = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      exact List.not_mem_nil (hsub z hz)
    rw [hE, Finset.card_empty]
    exact Nat.zero_le _
  | succ fuel ih =>
    intro L A hlen hpw hsub hno
    cases L with
    | nil =>
      have hE : A = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        exact List.not_mem_nil (hsub z hz)
      rw [hE, Finset.card_empty]
      exact Nat.zero_le _
    | cons x xs =>
      rw [List.pairwise_cons] at hpw
      simp only [List.length_cons] at hlen
      simp only [maxIndepAux]
      by_cases hx : x ∈ A
      · refine le_trans ?_ (le_max_right _ _)
        have hcard : A.card = (A.erase x).card + 1 := (Finset.card_erase_add_one hx).symm
        rw [hcard, Nat.add_comm 1]
        refine Nat.add_le_add_right ?_ 1
        refine ih (dropForb forb x xs) (A.erase x)
          (le_trans (dropForb_length forb x xs) (by omega)) (pairwise_dropForb hpw.2) ?_ ?_
        · intro z hz
          rw [Finset.mem_erase] at hz
          have hzL := hsub z hz.2
          rw [List.mem_cons] at hzL
          rcases hzL with rfl | hzxs
          · exact absurd rfl hz.1
          · exact mem_dropForb hzxs (by simp [hno x hx z hz.2 (hpw.1 z hzxs)])
        · intro i hi j hj hij
          exact hno i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij
      · refine le_trans ?_ (le_max_left _ _)
        refine ih xs A (by omega) hpw.2 ?_ hno
        intro z hz
        have hzL := hsub z hz
        rw [List.mem_cons] at hzL
        rcases hzL with rfl | hzxs
        · exact absurd hz hx
        · exact hzxs

theorem card_le_maxIndep (forb : ℕ → Bool)
    (L : List ℕ) (A : Finset ℕ) (hpw : L.Pairwise (· < ·))
    (hsub : ∀ z ∈ A, z ∈ L) (hno : ∀ i ∈ A, ∀ j ∈ A, i < j → forb (j - i) = false) :
    A.card ≤ maxIndep forb L :=
  card_le_maxIndepAux forb L.length L A (le_refl _) hpw hsub hno

theorem mem_range'_one {z start len : ℕ} :
    z ∈ List.range' start len → start ≤ z ∧ z < start + len := by
  induction len generalizing start with
  | zero => simp
  | succ len ih =>
    rw [List.range'_succ, List.mem_cons]
    rintro (rfl | h)
    · omega
    · have := ih h; omega

theorem range'_pairwise (start len : ℕ) : (List.range' start len).Pairwise (· < ·) := by
  induction len generalizing start with
  | zero => simp
  | succ len ih =>
    rw [List.range'_succ, List.pairwise_cons]
    refine ⟨fun b hb => ?_, ih (start + 1)⟩
    rw [List.mem_range'] at hb
    omega

theorem outgoing_lag_budget {k : ℕ} (hk : 3 ≤ k) {χ : ℕ → Fin k}
    (H : ¬ HasWeakMonoSum k (k * B (k - 1)) χ) {r : ℕ} (hr1 : 1 ≤ r) (hr10 : r ≤ 10)
    (costFn : Fin k → ℕ)
    (hKids : ∀ b : Fin k, b ≠ χ r →
      (patSet (k * B (k - 1)) χ [(r, χ r), (0, b)]).card + costFn b ≤ B (k - 2)) :
    (if χ (2 * r) = χ r then 0 else 1) + 1 + ∑ b ∈ ({χ r} : Finset (Fin k))ᶜ, costFn b ≤
      maxIndep (fun d => decide (1 ≤ d ∧ d < r ∧ χ d = χ r)) (List.range' 1 r) := by
  let N := k * B (k - 1)
  let a := χ r
  have hN30 : 30 ≤ N := N_ge_30 hk
  let Ta := (Finset.Icc (N - r + 1) N).filter (fun i => χ i = a)
  let rest := (patSet N χ [(0, a)]).filter (fun u => u ≤ N - r ∧ χ (u + r) ≠ a)
  have hsub_u : patSet N χ [(0, a)] ⊆
      Ta ∪ ((if χ (2 * r) = a then {r} else ∅) ∪ rest) := by
    intro u hu
    have hu0 := hu
    rw [patSet_singleton, Finset.mem_filter, Finset.mem_Icc] at hu
    obtain ⟨⟨hu1, huN⟩, hucol⟩ := hu
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hur : u ≤ N - r
    · by_cases hsum_a : χ (u + r) = a
      · apply Or.inr; apply Or.inl
        have hueq : u = r := eq_of_same_color H (x := u) (y := r) (by omega) (by omega)
          (by omega) hucol rfl hsum_a
        subst hueq
        have h2r : χ (2 * u) = a := by simpa [Nat.two_mul] using hsum_a
        simp [h2r]
      · exact Or.inr (Or.inr (Finset.mem_filter.2 ⟨hu0, hur, hsum_a⟩))
    · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, huN⟩, hucol⟩)
  have hrest_le : rest.card ≤ ∑ b ∈ ({a} : Finset (Fin k))ᶜ, (patSet N χ [(r, a), (0, b)]).card := by
    have hinj : rest.card = (rest.image (· + r)).card :=
      (Finset.card_image_of_injective rest fun x y h => by omega).symm
    rw [hinj]
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro s hs
    rw [Finset.mem_image] at hs
    obtain ⟨u, hu, rfl⟩ := hs
    rw [Finset.mem_filter, patSet_singleton, Finset.mem_filter, Finset.mem_Icc] at hu
    obtain ⟨⟨⟨hu1, _⟩, hucol⟩, hur, hdiff⟩ := hu
    rw [Finset.mem_biUnion]
    refine ⟨χ (u + r), by simpa using hdiff, ?_⟩
    simp only [patSet, Finset.mem_filter, Finset.mem_Icc, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rintro pc (rfl | rfl)
    · rw [Nat.add_sub_cancel]; exact ⟨by omega, hucol⟩
    · rw [Nat.sub_zero]; exact ⟨by omega, rfl⟩
  have hcard : (patSet N χ [(0, a)]).card ≤
      Ta.card + (if χ (2 * r) = a then 1 else 0) +
        ∑ b ∈ ({a} : Finset (Fin k))ᶜ, (patSet N χ [(r, a), (0, b)]).card := by
    have hu_card := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
    have hr_card := Finset.card_union_le (if χ (2 * r) = a then ({r} : Finset ℕ) else ∅) rest
    have hif : (if χ (2 * r) = a then ({r} : Finset ℕ) else ∅).card = if χ (2 * r) = a then 1 else 0 := by
      split_ifs <;> simp
    omega
  have hTa_le : Ta.card ≤ maxIndep (fun d => decide (1 ≤ d ∧ d < r ∧ χ d = a)) (List.range' 1 r) := by
    let A := Ta.image (· - (N - r))
    have hA_eq : Ta.card = A.card := by
      symm
      refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
      have hx' : x ∈ Ta := hx
      have hy' : y ∈ Ta := hy
      rw [Finset.mem_filter, Finset.mem_Icc] at hx' hy'
      change x - (N - r) = y - (N - r) at hxy
      omega
    rw [hA_eq]
    refine card_le_maxIndep _ (List.range' 1 r) A (range'_pairwise 1 r) ?_ ?_
    · intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      rw [List.mem_range']
      refine ⟨x - (N - r) - 1, by omega, by simp; omega⟩
    · intro i hi j hj hij
      rw [Finset.mem_image] at hi hj
      obtain ⟨x, hx, rfl⟩ := hi
      obtain ⟨y, hy, rfl⟩ := hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hx hy
      rw [decide_eq_false_iff_not]
      rintro ⟨_, _, hdiff_a⟩
      have hsum : (y - (N - r) - (x - (N - r))) + x = y := by omega
      have hlt : y - (N - r) - (x - (N - r)) < x := by omega
      exact H ⟨y - (N - r) - (x - (N - r)), x, by omega, hlt, by omega,
        hdiff_a.trans hx.2.symm, by rw [hsum]; exact hy.2.trans hdiff_a.symm⟩
  have hsum : ∑ b ∈ ({a} : Finset (Fin k))ᶜ, ((patSet N χ [(r, a), (0, b)]).card + costFn b) ≤
      (k - 1) * B (k - 2) :=
    calc ∑ b ∈ ({a} : Finset (Fin k))ᶜ, ((patSet N χ [(r, a), (0, b)]).card + costFn b)
        ≤ ∑ _b ∈ ({a} : Finset (Fin k))ᶜ, B (k - 2) := Finset.sum_le_sum fun b hb =>
          hKids b (by simpa using hb)
      _ = ({a} : Finset (Fin k))ᶜ.card * B (k - 2) := Finset.sum_const_nat (fun _ _ => rfl)
      _ = (k - 1) * B (k - 2) := by rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  rw [Finset.sum_add_distrib] at hsum
  have hB : B (k - 1) = (k - 1) * B (k - 2) + 2 := by
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    rw [hk1, B_succ, show k - 2 + 1 = k - 1 by omega]
  have hroot : (patSet N χ [(0, a)]).card = (k - 1) * B (k - 2) + 2 := by
    rw [← hB]
    exact root_card_eq (by omega) H a
  change (if χ (2 * r) = a then 0 else 1) + 1 + ∑ b ∈ ({a} : Finset (Fin k))ᶜ, costFn b ≤
    maxIndep (fun d => decide (1 ≤ d ∧ d < r ∧ χ d = a)) (List.range' 1 r)
  split_ifs at hcard ⊢ <;> omega

/-! ### Computable certificate checker and soundness -/

/-- Explicit deficit subtree for a translated pattern `P`. -/
inductive CostTree where
  | mk (x : ℕ) (missed : Bool) (children : List (ℕ × CostTree)) : CostTree

/-- Explicit refutation tree over prefix words of length `≤ 20`. -/
inductive RefuteTree where
  | branch (children : List RefuteTree) : RefuteTree
  | triple (x y : ℕ) : RefuteTree
  | rootFail (a : ℕ) (ct : CostTree) : RefuteTree
  | inLagFail (r : ℕ) (cts : List (ℕ × CostTree)) : RefuteTree
  | outLagFail (r : ℕ) (cts : List (ℕ × CostTree)) : RefuteTree
  | sub (id : ℕ) : RefuteTree

/-- Read 1-based position `pos` (`1 ≤ pos ≤ w.length`) from reversed prefix list `w`. -/
def getAt (w : List ℕ) (pos : ℕ) : ℕ :=
  w.getD (w.length - pos) 0

theorem getAt_cons_lt {w : List ℕ} {c pos : ℕ} (_h1 : 1 ≤ pos) (hle : pos ≤ w.length) :
    getAt (c :: w) pos = getAt w pos := by
  simp only [getAt, List.length_cons]
  rw [show w.length + 1 - pos = (w.length - pos) + 1 by omega]
  rfl

theorem getAt_cons_top {w : List ℕ} {c : ℕ} :
    getAt (c :: w) (w.length + 1) = c := by
  simp [getAt]

def matchesPrefixBool (w : List ℕ) (pivots : List (ℕ × ℕ)) (y : ℕ) : Bool :=
  pivots.all (fun pc => Nat.blt pc.1 y && (getAt w (y - pc.1) == pc.2))

def noEarlierLoop (w : List ℕ) (pivots : List (ℕ × ℕ)) (start : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => !matchesPrefixBool w pivots start && noEarlierLoop w pivots (start + 1) len

def noEarlierMatch (w : List ℕ) (pivots : List (ℕ × ℕ)) (start x : ℕ) : Bool :=
  noEarlierLoop w pivots start (x - start)

def missedCheckBool (w : List ℕ) (n : ℕ) (pivots : List (ℕ × ℕ)) (x : ℕ) : Bool :=
  pivots.all fun pc =>
    let y := 2 * x - pc.1
    pivots.any fun pc' => Nat.blt pc'.1 y && Nat.ble (y - pc'.1) n && (getAt w (y - pc'.1) != pc'.2)

def b2n (b : Bool) : ℕ := if b then 1 else 0

theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by cases b <;> decide

mutual
def checkCostKids (w : List ℕ) (n m : ℕ) (x : ℕ) (pivots : List (ℕ × ℕ))
    (used : List ℕ) (kids : List (ℕ × CostTree)) : Option ℕ :=
  match kids with
  | [] => some 0
  | (c, sub) :: rest =>
    if Nat.blt c m && !(used.elem c) then
      match checkCost w n m x ((x, c) :: pivots) sub with
      | none => none
      | some v =>
        match checkCostKids w n m x pivots (c :: used) rest with
        | none => none
        | some vr => some (v + vr)
    else none

def checkCost (w : List ℕ) (n m maxP : ℕ) (pivots : List (ℕ × ℕ)) : CostTree → Option ℕ
  | .mk x missed children =>
    if Nat.blt maxP x && Nat.ble x n && matchesPrefixBool w pivots x &&
        noEarlierMatch w pivots (maxP + 1) x then
      if !missed || missedCheckBool w n pivots x then
        match checkCostKids w n m x pivots (pivots.map Prod.snd) children with
        | none => none
        | some vr => some (b2n missed + vr)
      else none
    else none
end

def checkOutKids (w : List ℕ) (n m r a : ℕ) (used : List ℕ) (kids : List (ℕ × CostTree)) : Option ℕ :=
  match kids with
  | [] => some 0
  | (b, sub) :: rest =>
    if Nat.blt b m && !(used.elem b) then
      match checkCost w n m r [(r, a), (0, b)] sub with
      | none => none
      | some v =>
        match checkOutKids w n m r a (b :: used) rest with
        | none => none
        | some vr => some (v + vr)
    else none

mutual
def checkChildren (okSub : ℕ → List ℕ → ℕ → ℕ → Bool) (w : List ℕ) (n m c : ℕ) : List RefuteTree → Bool
  | [] => c == m + 1
  | t :: rest =>
    (match t with
    | .triple x y =>
      Nat.blt c m && Nat.blt 0 x && Nat.blt x y && (x + y == n + 1) &&
        (getAt w x == c) && (getAt w y == c)
    | _ => checkRefute okSub (c :: w) (n + 1) (if c == m then m + 1 else m) t) &&
      checkChildren okSub w n m (c + 1) rest

def checkRefute (okSub : ℕ → List ℕ → ℕ → ℕ → Bool) (w : List ℕ) (n m : ℕ) : RefuteTree → Bool
  | .branch children => Nat.blt n 20 && checkChildren okSub w n m 0 children
  | .triple _ _ => false
  | .rootFail a ct =>
    if Nat.blt a m then
      match checkCost w n m 0 [(0, a)] ct with
      | some v => Nat.ble 1 v
      | none => false
    else false
  | .inLagFail r cts =>
    if Nat.ble 1 r && Nat.ble r n && Nat.ble r 10 then
      let a := getAt w r
      let mr := b2n (Nat.ble (2 * r) n && getAt w (2 * r) != a)
      let hr := ((List.range' 1 r).filter (fun i => getAt w i == a)).length
      match checkCostKids w n m r [(0, a)] [a] cts with
      | some v => Nat.ble hr (mr + v)
      | none => false
    else false
  | .outLagFail r cts =>
    if Nat.ble 1 r && Nat.ble r n && Nat.ble r 10 then
      let a := getAt w r
      let mr := b2n (Nat.ble (2 * r) n && getAt w (2 * r) != a)
      let forb : ℕ → Bool := fun d => Nat.ble 1 d && Nat.blt d r && (getAt w d == a)
      let cap := maxIndep forb (List.range' 1 r)
      match checkOutKids w n m r a [a] cts with
      | some v => Nat.ble cap (mr + v)
      | none => false
    else false
  | .sub id => okSub id w n m
end

/-! ### Soundness proofs -/

/-- `φ : ℕ → Fin k` injectively embeds alphabet `0..m-1` matching prefix word `w[1..n]`. -/
def MatchesWord {k : ℕ} (w : List ℕ) (n m : ℕ) (φ : ℕ → Fin k) (χ : ℕ → Fin k) : Prop :=
  w.length = n ∧
  (∀ i j, i < m → j < m → φ i = φ j → i = j) ∧
  (∀ pos, 1 ≤ pos → pos ≤ n → getAt w pos < m ∧ χ pos = φ (getAt w pos))

def mapPivots {k : ℕ} (φ : ℕ → Fin k) (pivots : List (ℕ × ℕ)) : List (ℕ × Fin k) :=
  pivots.map (fun pc => (pc.1, φ pc.2))

def ValidPivots (n m maxP : ℕ) (pivots : List (ℕ × ℕ)) : Prop :=
  pivots ≠ [] ∧
  (pivots.map Prod.snd).Nodup ∧
  (∀ pc ∈ pivots, pc.1 ≤ maxP ∧ pc.2 < m) ∧
  maxP ≤ n ∧
  (maxP = 0 ∨ ∃ pc ∈ pivots, pc.1 = maxP)

theorem ValidPivots.nodup_map {k : ℕ} {φ : ℕ → Fin k} {n m maxP : ℕ} {pivots : List (ℕ × ℕ)}
    (hV : ValidPivots n m maxP pivots)
    (hinj : ∀ i j, i < m → j < m → φ i = φ j → i = j) :
    ((mapPivots φ pivots).map Prod.snd).Nodup := by
  have hmap : (mapPivots φ pivots).map Prod.snd = (pivots.map Prod.snd).map φ := by
    simp [mapPivots, List.map_map, Function.comp_def]
  rw [hmap]
  refine hV.2.1.map_on ?_
  intro a ha b hb hab
  simp only [List.mem_map] at ha hb
  obtain ⟨pa, hpa, rfl⟩ := ha
  obtain ⟨pb, hpb, rfl⟩ := hb
  exact hinj pa.2 pb.2 (hV.2.2.1 pa hpa).2 (hV.2.2.1 pb hpb).2 hab

theorem ValidPivots.length_le {k : ℕ} (hk : 3 ≤ k) {w : List ℕ} {n m maxP : ℕ}
    {φ : ℕ → Fin k} {χ : ℕ → Fin k} {pivots : List (ℕ × ℕ)}
    (hMW : MatchesWord w n m φ χ) (hV : ValidPivots n m maxP pivots) :
    pivots.length ≤ k := by
  have _hk := hk
  have hnd := hV.nodup_map hMW.2.1
  have hc := card_patColors hnd
  have hu : (patColors (mapPivots φ pivots)).card ≤ k :=
    (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
  calc pivots.length = (mapPivots φ pivots).length := (List.length_map _).symm
    _ = (patColors (mapPivots φ pivots)).card := hc.symm
    _ ≤ k := hu

theorem ValidPivots.maxP_lt {k N : ℕ} {φ : ℕ → Fin k} {χ : ℕ → Fin k} {n m maxP : ℕ}
    {pivots : List (ℕ × ℕ)} (hV : ValidPivots n m maxP pivots)
    {s : ℕ} (hs : s ∈ patSet N χ (mapPivots φ pivots)) : maxP < s := by
  simp only [patSet, Finset.mem_filter, Finset.mem_Icc] at hs
  rcases hV.2.2.2.2 with rfl | ⟨pc, hpc, rfl⟩
  · omega
  · have hm : (pc.1, φ pc.2) ∈ mapPivots φ pivots := List.mem_map.2 ⟨pc, hpc, rfl⟩
    exact (hs.2 _ hm).1

theorem matchesPrefixBool_true {k N : ℕ} {w : List ℕ} {n m maxP y : ℕ}
    {φ : ℕ → Fin k} {χ : ℕ → Fin k} {pivots : List (ℕ × ℕ)}
    (hMW : MatchesWord w n m φ χ) (_hV : ValidPivots n m maxP pivots)
    (hy1 : 1 ≤ y) (hyn : y ≤ n) (hyN : y ≤ N)
    (hbool : matchesPrefixBool w pivots y = true) :
    y ∈ patSet N χ (mapPivots φ pivots) := by
  simp only [matchesPrefixBool, List.all_eq_true, Bool.and_eq_true, Nat.blt_eq,
    beq_iff_eq] at hbool
  rw [patSet, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨hy1, hyN⟩, ?_⟩
  intro pc_k hpc_k
  simp only [mapPivots, List.mem_map] at hpc_k
  obtain ⟨pc, hpc, rfl⟩ := hpc_k
  obtain ⟨hlt, hget⟩ := hbool pc hpc
  have h1 : 1 ≤ y - pc.1 := by omega
  have h2 : y - pc.1 ≤ n := by omega
  refine ⟨hlt, ?_⟩
  have hχ := (hMW.2.2 (y - pc.1) h1 h2).2
  rw [hget] at hχ
  exact hχ

theorem matchesPrefixBool_of_mem {k N : ℕ} {w : List ℕ} {n m maxP y : ℕ}
    {φ : ℕ → Fin k} {χ : ℕ → Fin k} {pivots : List (ℕ × ℕ)}
    (hMW : MatchesWord w n m φ χ) (hV : ValidPivots n m maxP pivots)
    (hyn : y ≤ n) (hy : y ∈ patSet N χ (mapPivots φ pivots)) :
    matchesPrefixBool w pivots y = true := by
  rw [patSet, Finset.mem_filter, Finset.mem_Icc] at hy
  simp only [matchesPrefixBool, List.all_eq_true, Bool.and_eq_true, Nat.blt_eq,
    beq_iff_eq] at hy ⊢
  intro pc hpc
  have hmem : (pc.1, φ pc.2) ∈ mapPivots φ pivots := List.mem_map.2 ⟨pc, hpc, rfl⟩
  obtain ⟨hlt, hcol⟩ := hy.2 (pc.1, φ pc.2) hmem
  refine ⟨hlt, ?_⟩
  have hget := hMW.2.2 (y - pc.1) (by omega) (by omega)
  exact hMW.2.1 (getAt w (y - pc.1)) pc.2 hget.1 (hV.2.2.1 pc hpc).2 (hget.2.symm.trans hcol)

theorem noEarlierLoop_true {w : List ℕ} {pivots : List (ℕ × ℕ)} :
    ∀ len start, noEarlierLoop w pivots start len = true →
      ∀ s, start ≤ s → s < start + len → matchesPrefixBool w pivots s = false := by
  intro len
  induction len with
  | zero => intro start _ s hs1 hs2; omega
  | succ len ih =>
    intro start h s hs1 hs2
    simp only [noEarlierLoop, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases Nat.eq_or_lt_of_le hs1 with rfl | hlt
    · exact h.1
    · exact ih (start + 1) h.2 s hlt (by omega)

theorem noEarlierMatch_min {k N : ℕ} {w : List ℕ} {n m maxP x : ℕ}
    {φ : ℕ → Fin k} {χ : ℕ → Fin k} {pivots : List (ℕ × ℕ)}
    (hMW : MatchesWord w n m φ χ) (hV : ValidPivots n m maxP pivots)
    (hx_gt : maxP < x) (hxn : x ≤ n)
    (hno : noEarlierMatch w pivots (maxP + 1) x = true)
    {s : ℕ} (hs : s ∈ patSet N χ (mapPivots φ pivots)) : x ≤ s := by
  by_contra hlt
  have hs_lt : s < x := by omega
  have hs_gt : maxP < s := hV.maxP_lt hs
  have hfalse := noEarlierLoop_true (x - (maxP + 1)) (maxP + 1) hno s hs_gt (by omega)
  have htrue := matchesPrefixBool_of_mem hMW hV (by omega) hs
  rw [htrue] at hfalse
  cases hfalse

theorem missedCheckBool_sound {k N : ℕ} {w : List ℕ} {n m maxP x : ℕ}
    {φ : ℕ → Fin k} {χ : ℕ → Fin k} {pivots : List (ℕ × ℕ)}
    (hMW : MatchesWord w n m φ χ) (hV : ValidPivots n m maxP pivots)
    (hmiss : missedCheckBool w n pivots x = true) :
    ∀ pc ∈ mapPivots φ pivots, 2 * x - pc.1 ∉ patSet N χ (mapPivots φ pivots) := by
  simp only [missedCheckBool, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    Nat.blt_eq, Nat.ble_eq, bne_iff_ne, ne_eq] at hmiss
  intro pc_k hpc_k hmem
  simp only [mapPivots, List.mem_map] at hpc_k
  obtain ⟨pc, hpc, rfl⟩ := hpc_k
  obtain ⟨pc', hpc', ⟨⟨hlt, hle⟩, hne⟩⟩ := hmiss pc hpc
  rw [patSet, Finset.mem_filter, Finset.mem_Icc] at hmem
  have hmem' : (pc'.1, φ pc'.2) ∈ mapPivots φ pivots := List.mem_map.2 ⟨pc', hpc', rfl⟩
  obtain ⟨_, hcol⟩ := hmem.2 (pc'.1, φ pc'.2) hmem'
  have hget := hMW.2.2 (2 * x - pc.1 - pc'.1) (by omega) hle
  have heq := hMW.2.1 _ _ hget.1 (hV.2.2.1 pc' hpc').2 (hget.2.symm.trans hcol)
  exact hne heq

mutual
def costSize : CostTree → ℕ
  | .mk _ _ kids => 1 + kidsSize kids

def kidsSize : List (ℕ × CostTree) → ℕ
  | [] => 0
  | (_, ct) :: rest => costSize ct + kidsSize rest
end

theorem costSize_eq (x : ℕ) (missed : Bool) (kids : List (ℕ × CostTree)) :
    costSize (.mk x missed kids) = 1 + kidsSize kids := rfl

theorem costSize_le_kidsSize {c : ℕ} {sub : CostTree} {kids : List (ℕ × CostTree)}
    (hm : (c, sub) ∈ kids) : costSize sub ≤ kidsSize kids := by
  induction kids with
  | nil => cases hm
  | cons kv rest ih =>
    rcases List.mem_cons.1 hm with rfl | hmem
    · simp [kidsSize]
    · exact le_trans (ih hmem) (by simp [kidsSize])

def lookupKidCost {k : ℕ} (w : List ℕ) (n m x : ℕ) (pivots : List (ℕ × ℕ)) (φ : ℕ → Fin k)
    (kids : List (ℕ × CostTree)) (b : Fin k) : ℕ :=
  match kids with
  | [] => 0
  | (c, sub) :: rest =>
    if φ c == b then (checkCost w n m x ((x, c) :: pivots) sub).getD 0
    else lookupKidCost w n m x pivots φ rest b

theorem checkCostKids_mem {w : List ℕ} {n m x : ℕ} {pivots : List (ℕ × ℕ)}
    {used : List ℕ} {kids : List (ℕ × CostTree)} {vr : ℕ} :
    checkCostKids w n m x pivots used kids = some vr →
    ∀ c sub, (c, sub) ∈ kids → c < m ∧ c ∉ used := by
  induction kids generalizing used vr with
  | nil => intro _ c sub hm; cases hm
  | cons kv rest ih =>
    obtain ⟨c0, sub0⟩ := kv
    intro hEval c sub hm
    simp only [checkCostKids] at hEval
    split_ifs at hEval with hcond
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.elem_eq_mem,
      decide_eq_false_iff_not] at hcond
    cases hcEval : checkCost w n m x ((x, c0) :: pivots) sub0 with
    | none => rw [hcEval] at hEval; simp at hEval
    | some _ =>
      rw [hcEval] at hEval
      cases hrEval : checkCostKids w n m x pivots (c0 :: used) rest with
      | none => rw [hrEval] at hEval; simp at hEval
      | some vr' =>
        rcases List.mem_cons.1 hm with heq | hmem
        · cases heq; exact hcond
        · obtain ⟨h1, h2⟩ := ih hrEval c sub hmem
          exact ⟨h1, fun hu => h2 (List.mem_cons_of_mem _ hu)⟩

theorem lookupKidCost_zero {k : ℕ} (w : List ℕ) (n m x : ℕ) (pivots : List (ℕ × ℕ)) (φ : ℕ → Fin k)
    (kids : List (ℕ × CostTree)) (b : Fin k) (h : ∀ c sub, (c, sub) ∈ kids → φ c ≠ b) :
    lookupKidCost w n m x pivots φ kids b = 0 := by
  induction kids with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨c, sub⟩ := kv
    simp only [lookupKidCost]
    have hne : φ c ≠ b := h c sub List.mem_cons_self
    simp [beq_iff_eq, hne, ih (fun c' sub' hm => h c' sub' (List.mem_cons_of_mem _ hm))]

theorem checkCostKids_sum {k N : ℕ} {χ : ℕ → Fin k} (H : ¬ HasWeakMonoSum k N χ)
    {w : List ℕ} {n m x : ℕ} {φ : ℕ → Fin k}
    (hMW : MatchesWord w n m φ χ)
    {pivots : List (ℕ × ℕ)} {kids : List (ℕ × CostTree)} {used : List ℕ} {vr : ℕ}
    (hAllUsed : ∀ pc ∈ pivots, pc.2 ∈ used)
    (hNdP : (pivots.map Prod.snd).Nodup)
    (hP_bnd : ∀ pc ∈ pivots, pc.2 < m)
    (hP_ne : pivots ≠ [])
    (hKidsSpec : ∀ c sub, (c, sub) ∈ kids →
      ∀ v, checkCost w n m x ((x, c) :: pivots) sub = some v →
        (patSet N χ (mapPivots φ ((x, c) :: pivots))).card + v ≤ B (k - pivots.length - 1))
    (hEval : checkCostKids w n m x pivots used kids = some vr) :
    ∑ b ∈ (patColors (mapPivots φ pivots))ᶜ, lookupKidCost w n m x pivots φ kids b = vr ∧
      ∀ b ∈ (patColors (mapPivots φ pivots))ᶜ,
        (patSet N χ ((x, b) :: mapPivots φ pivots)).card +
          lookupKidCost w n m x pivots φ kids b ≤ B (k - pivots.length - 1) := by
  have hndP : ((mapPivots φ pivots).map Prod.snd).Nodup := by
    rw [show (mapPivots φ pivots).map Prod.snd = (pivots.map Prod.snd).map φ by
      simp [mapPivots, List.map_map, Function.comp_def]]
    exact hNdP.map_on fun a ha b hb hab => by
      simp only [List.mem_map] at ha hb
      obtain ⟨pa, hpa, rfl⟩ := ha
      obtain ⟨pb, hpb, rfl⟩ := hb
      exact hMW.2.1 pa.2 pb.2 (hP_bnd pa hpa) (hP_bnd pb hpb) hab
  have hcard_le : pivots.length ≤ k := by
    have hc := card_patColors hndP
    have hu : (patColors (mapPivots φ pivots)).card ≤ k :=
      (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
    calc pivots.length = (mapPivots φ pivots).length := (List.length_map _).symm
      _ = (patColors (mapPivots φ pivots)).card := hc.symm
      _ ≤ k := hu
  have hpos : 0 < pivots.length := List.length_pos_of_ne_nil hP_ne
  induction kids generalizing used vr with
  | nil =>
    simp only [checkCostKids, Option.some.injEq] at hEval
    subst hEval
    refine ⟨by simp [lookupKidCost], fun b hb => ?_⟩
    simp only [lookupKidCost, Nat.add_zero]
    have hnd' : (((x, b) :: mapPivots φ pivots).map Prod.snd).Nodup := by
      simp only [List.map_cons, List.nodup_cons]
      exact ⟨by simpa [patColors] using hb, hndP⟩
    have hlen : ((x, b) :: mapPivots φ pivots).length + (k - pivots.length - 1) = k := by
      have hc' := card_patColors hnd'
      have hu' : (patColors ((x, b) :: mapPivots φ pivots)).card ≤ k :=
        (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
      have hle' : ((x, b) :: mapPivots φ pivots).length ≤ k := hc'.symm.trans_le hu'
      simp only [List.length_cons, mapPivots, List.length_map] at hle' ⊢
      omega
    exact pat_card_le H (k - pivots.length - 1) ((x, b) :: mapPivots φ pivots)
      (List.cons_ne_nil _ _) hnd' hlen
  | cons kv rest ih =>
    obtain ⟨c, sub⟩ := kv
    simp only [checkCostKids] at hEval
    split_ifs at hEval with hcond
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.elem_eq_mem,
      decide_eq_false_iff_not] at hcond
    obtain ⟨hcm, hc_not_used⟩ := hcond
    cases hcEval : checkCost w n m x ((x, c) :: pivots) sub with
    | none => rw [hcEval] at hEval; simp at hEval
    | some vc =>
      rw [hcEval] at hEval
      cases hrEval : checkCostKids w n m x pivots (c :: used) rest with
      | none => rw [hrEval] at hEval; simp at hEval
      | some vrest =>
        rw [hrEval] at hEval
        simp only [Option.some.injEq] at hEval
        subst hEval
        have hUsed' : ∀ pc ∈ pivots, pc.2 ∈ c :: used := fun pc hpc =>
          List.mem_cons_of_mem _ (hAllUsed pc hpc)
        have hRestSpec : ∀ c' sub', (c', sub') ∈ rest →
            ∀ v, checkCost w n m x ((x, c') :: pivots) sub' = some v →
              (patSet N χ (mapPivots φ ((x, c') :: pivots))).card + v ≤ B (k - pivots.length - 1) :=
          fun c' sub' hm => hKidsSpec c' sub' (List.mem_cons_of_mem _ hm)
        obtain ⟨ih_sum, ih_bnd⟩ := ih hUsed' hRestSpec hrEval
        have hcb_not_mem : φ c ∈ (patColors (mapPivots φ pivots))ᶜ := by
          rw [Finset.mem_compl, mem_patColors]
          rintro ⟨p, hp⟩
          simp only [mapPivots, List.mem_map] at hp
          obtain ⟨pc, hpc, heq⟩ := hp
          have heq2 : φ pc.2 = φ c := congrArg Prod.snd heq
          have hpeq : pc.2 = c := hMW.2.1 pc.2 c (hP_bnd pc hpc) hcm heq2
          exact hc_not_used (hpeq ▸ hAllUsed pc hpc)
        have hrest_mem := checkCostKids_mem hrEval
        have hrest_zero_at_c : lookupKidCost w n m x pivots φ rest (φ c) = 0 := by
          refine lookupKidCost_zero w n m x pivots φ rest (φ c) fun c' sub' hm heq => ?_
          obtain ⟨hc'm, hc'nu⟩ := hrest_mem c' sub' hm
          have hpeq : c' = c := hMW.2.1 c' c hc'm hcm heq
          exact hc'nu (hpeq ▸ List.mem_cons_self)
        have hlookup_self : lookupKidCost w n m x pivots φ ((c, sub) :: rest) (φ c) = vc := by
          simp [lookupKidCost, hcEval]
        have hlookup_ne : ∀ b : Fin k, b ≠ φ c →
            lookupKidCost w n m x pivots φ ((c, sub) :: rest) b =
              lookupKidCost w n m x pivots φ rest b := by
          intro b hne
          simp [lookupKidCost, beq_iff_eq, hne.symm]
        constructor
        · rw [← Finset.add_sum_erase _ _ hcb_not_mem, hlookup_self]
          have hsum_er : ∑ b ∈ (patColors (mapPivots φ pivots))ᶜ.erase (φ c),
              lookupKidCost w n m x pivots φ ((c, sub) :: rest) b =
              ∑ b ∈ (patColors (mapPivots φ pivots))ᶜ.erase (φ c),
              lookupKidCost w n m x pivots φ rest b :=
            Finset.sum_congr rfl fun b hb => hlookup_ne b (Finset.ne_of_mem_erase hb)
          rw [hsum_er]
          have hrest_full := Finset.add_sum_erase (patColors (mapPivots φ pivots))ᶜ
            (lookupKidCost w n m x pivots φ rest) hcb_not_mem
          rw [hrest_zero_at_c, Nat.zero_add] at hrest_full
          rw [hrest_full, ih_sum]
        · intro b hb
          by_cases hbc : b = φ c
          · subst hbc
            rw [hlookup_self]
            exact hKidsSpec c sub List.mem_cons_self vc hcEval
          · rw [hlookup_ne b hbc]
            exact ih_bnd b hb

theorem checkCost_sound {k N : ℕ} {χ : ℕ → Fin k} (H : ¬ HasWeakMonoSum k N χ)
    {w : List ℕ} {n m : ℕ} {φ : ℕ → Fin k}
    (hMW : MatchesWord w n m φ χ) (hnN : n ≤ N) :
    ∀ (sz : ℕ) (ct : CostTree), costSize ct ≤ sz →
    ∀ {maxP : ℕ} {pivots : List (ℕ × ℕ)} {v : ℕ},
      ValidPivots n m maxP pivots →
      checkCost w n m maxP pivots ct = some v →
      (patSet N χ (mapPivots φ pivots)).card + v ≤ B (k - pivots.length) := by
  intro sz
  induction sz with
  | zero =>
    intro ct hsz
    cases ct with
    | mk x missed kids =>
      simp only [costSize_eq] at hsz
      omega
  | succ sz ih =>
    intro ct hsz maxP pivots v hV hEval
    cases ct with
    | mk x missed kids =>
      simp only [checkCost] at hEval
      split_ifs at hEval with h1 h2
      · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h1
        obtain ⟨⟨⟨hmaxPx, hxn⟩, hmatch⟩, hnoEar⟩ := h1
        cases hkEval : checkCostKids w n m x pivots (pivots.map Prod.snd) kids with
        | none => rw [hkEval] at hEval; simp at hEval
        | some vr =>
          rw [hkEval] at hEval
          simp only [Option.some.injEq] at hEval
          subst hEval
          have hx_gt_all : ∀ pc ∈ pivots, pc.1 < x := fun pc hpc =>
            lt_of_le_of_lt (hV.2.2.1 pc hpc).1 hmaxPx
          have hx1 : 1 ≤ x := by omega
          have hx_mem : x ∈ patSet N χ (mapPivots φ pivots) :=
            matchesPrefixBool_true hMW hV hx1 hxn (le_trans hxn hnN) hmatch
          have hS : (patSet N χ (mapPivots φ pivots)).Nonempty := ⟨x, hx_mem⟩
          have hmin : (patSet N χ (mapPivots φ pivots)).min' hS = x := by
            refine le_antisymm ((patSet N χ (mapPivots φ pivots)).min'_le x hx_mem) ?_
            exact noEarlierMatch_min hMW hV hmaxPx hxn hnoEar ((patSet N χ (mapPivots φ pivots)).min'_mem hS)
          have hAllUsed : ∀ pc ∈ pivots, pc.2 ∈ pivots.map Prod.snd := fun pc hpc =>
            List.mem_map.2 ⟨pc, hpc, rfl⟩
          have hKidsMem := checkCostKids_mem hkEval
          have hKidsSpec : ∀ c sub, (c, sub) ∈ kids →
              ∀ vc, checkCost w n m x ((x, c) :: pivots) sub = some vc →
                (patSet N χ (mapPivots φ ((x, c) :: pivots))).card + vc ≤ B (k - pivots.length - 1) := by
            intro c sub hc_mem vc hvc
            obtain ⟨hcm, hcnu⟩ := hKidsMem c sub hc_mem
            have hV' : ValidPivots n m x ((x, c) :: pivots) := by
              refine ⟨List.cons_ne_nil _ _, ?_, ?_, hxn, Or.inr ⟨(x, c), List.mem_cons_self, rfl⟩⟩
              · simp only [List.map_cons, List.nodup_cons]
                exact ⟨hcnu, hV.2.1⟩
              · intro pc hpc
                rcases List.mem_cons.1 hpc with rfl | hpc'
                · exact ⟨le_refl _, hcm⟩
                · exact ⟨le_of_lt (hx_gt_all pc hpc'), (hV.2.2.1 pc hpc').2⟩
            have hsub_sz : costSize sub ≤ sz := by
              have hle := costSize_le_kidsSize hc_mem
              rw [costSize_eq] at hsz
              omega
            have hres := ih sub hsub_sz hV' hvc
            rw [show k - pivots.length - 1 = k - (pivots.length + 1) by omega]
            simpa [List.length_cons] using hres
          obtain ⟨hsum_eq, hsum_bnd⟩ := checkCostKids_sum H hMW hAllUsed hV.2.1
            (fun pc hpc => (hV.2.2.1 pc hpc).2) hV.1 hKidsSpec hkEval
          have hKidsBnd' : ∀ b ∈ (patColors (mapPivots φ pivots))ᶜ,
              (patSet N χ (((patSet N χ (mapPivots φ pivots)).min' hS, b) :: mapPivots φ pivots)).card +
                lookupKidCost w n m x pivots φ kids b ≤ B (k - (mapPivots φ pivots).length - 1) := by
            intro b hb
            rw [hmin]
            simpa [mapPivots] using hsum_bnd b hb
          have hhm1 : b2n missed ≤ 1 := b2n_le_one missed
          have hmMiss : b2n missed = 1 →
              ∀ pc ∈ mapPivots φ pivots,
                2 * (patSet N χ (mapPivots φ pivots)).min' hS - pc.1 ∉
                  patSet N χ (mapPivots φ pivots) := by
            intro hm1
            have hmissed_true : missed = true := by
              cases missed
              · simp [b2n] at hm1
              · rfl
            simp only [hmissed_true, Bool.not_true, Bool.false_or] at h2
            rw [hmin]
            exact missedCheckBool_sound hMW hV h2
          have hP_len : (mapPivots φ pivots).length ≤ k := by
            have hndP := hV.nodup_map hMW.2.1
            have hc := card_patColors hndP
            have hu : (patColors (mapPivots φ pivots)).card ≤ k :=
              (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
            exact hc.symm.trans_le hu
          have hP_ne : mapPivots φ pivots ≠ [] := fun h => hV.1 (List.map_eq_nil_iff.1 h)
          have hstep := pat_step_bound H hP_ne (hV.nodup_map hMW.2.1)
            (b2n missed) hhm1 hmMiss (lookupKidCost w n m x pivots φ kids) hKidsBnd' hP_len
          rw [hsum_eq] at hstep
          simpa [mapPivots] using hstep

def lookupOutCost {k : ℕ} (w : List ℕ) (n m r a : ℕ) (φ : ℕ → Fin k)
    (kids : List (ℕ × CostTree)) (b : Fin k) : ℕ :=
  match kids with
  | [] => 0
  | (c, sub) :: rest =>
    if φ c == b then (checkCost w n m r [(r, a), (0, c)] sub).getD 0
    else lookupOutCost w n m r a φ rest b

theorem checkOutKids_mem {w : List ℕ} {n m r a : ℕ}
    {used : List ℕ} {kids : List (ℕ × CostTree)} {vr : ℕ} :
    checkOutKids w n m r a used kids = some vr →
    ∀ c sub, (c, sub) ∈ kids → c < m ∧ c ∉ used := by
  induction kids generalizing used vr with
  | nil => intro _ c sub hm; cases hm
  | cons kv rest ih =>
    obtain ⟨c0, sub0⟩ := kv
    intro hEval c sub hm
    simp only [checkOutKids] at hEval
    split_ifs at hEval with hcond
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.elem_eq_mem,
      decide_eq_false_iff_not] at hcond
    cases hcEval : checkCost w n m r [(r, a), (0, c0)] sub0 with
    | none => rw [hcEval] at hEval; simp at hEval
    | some _ =>
      rw [hcEval] at hEval
      cases hrEval : checkOutKids w n m r a (c0 :: used) rest with
      | none => rw [hrEval] at hEval; simp at hEval
      | some vr' =>
        rcases List.mem_cons.1 hm with heq | hmem
        · cases heq; exact hcond
        · obtain ⟨h1, h2⟩ := ih hrEval c sub hmem
          exact ⟨h1, fun hu => h2 (List.mem_cons_of_mem _ hu)⟩

theorem lookupOutCost_zero {k : ℕ} (w : List ℕ) (n m r a : ℕ) (φ : ℕ → Fin k)
    (kids : List (ℕ × CostTree)) (b : Fin k) (h : ∀ c sub, (c, sub) ∈ kids → φ c ≠ b) :
    lookupOutCost w n m r a φ kids b = 0 := by
  induction kids with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨c, sub⟩ := kv
    simp only [lookupOutCost]
    have hne : φ c ≠ b := h c sub List.mem_cons_self
    simp [beq_iff_eq, hne, ih (fun c' sub' hm => h c' sub' (List.mem_cons_of_mem _ hm))]

theorem checkOutKids_sum {k N : ℕ} {χ : ℕ → Fin k} (H : ¬ HasWeakMonoSum k N χ)
    {w : List ℕ} {n m r a : ℕ} {φ : ℕ → Fin k}
    (hMW : MatchesWord w n m φ χ) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hnN : n ≤ N) (ham : a < m)
    {kids : List (ℕ × CostTree)} {used : List ℕ} {vr : ℕ}
    (ha_used : a ∈ used)
    (hEval : checkOutKids w n m r a used kids = some vr) :
    ∑ b ∈ ({φ a} : Finset (Fin k))ᶜ, lookupOutCost w n m r a φ kids b = vr ∧
      ∀ b ∈ ({φ a} : Finset (Fin k))ᶜ,
        (patSet N χ [(r, φ a), (0, b)]).card + lookupOutCost w n m r a φ kids b ≤ B (k - 2) := by
  induction kids generalizing used vr with
  | nil =>
    simp only [checkOutKids, Option.some.injEq] at hEval
    subst hEval
    refine ⟨by simp [lookupOutCost], fun b hb => ?_⟩
    simp only [lookupOutCost, Nat.add_zero]
    have hne : b ≠ φ a := by simpa using hb
    have hnd : (([(r, φ a), (0, b)] : List (ℕ × Fin k)).map Prod.snd).Nodup := by
      simp [hne.symm]
    have hk2 : 2 ≤ k := by
      have hcard : 2 ≤ (Finset.univ : Finset (Fin k)).card :=
        Finset.one_lt_card_iff.2 ⟨b, φ a, Finset.mem_univ _, Finset.mem_univ _, hne⟩
      simpa [Fintype.card_fin] using hcard
    exact pat_card_le H (k - 2) [(r, φ a), (0, b)] (List.cons_ne_nil _ _) hnd
      (by simp only [List.length_cons, List.length_nil]; omega)
  | cons kv rest ih =>
    obtain ⟨c, sub⟩ := kv
    simp only [checkOutKids] at hEval
    split_ifs at hEval with hcond
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.elem_eq_mem,
      decide_eq_false_iff_not] at hcond
    obtain ⟨hcm, hc_not_used⟩ := hcond
    cases hcEval : checkCost w n m r [(r, a), (0, c)] sub with
    | none => rw [hcEval] at hEval; simp at hEval
    | some vc =>
      rw [hcEval] at hEval
      cases hrEval : checkOutKids w n m r a (c :: used) rest with
      | none => rw [hrEval] at hEval; simp at hEval
      | some vrest =>
        rw [hrEval] at hEval
        simp only [Option.some.injEq] at hEval
        subst hEval
        obtain ⟨ih_sum, ih_bnd⟩ := ih (List.mem_cons_of_mem _ ha_used) hrEval
        have hca : φ c ≠ φ a := fun heq => hc_not_used (hMW.2.1 c a hcm ham heq ▸ ha_used)
        have hcb_not_mem : φ c ∈ ({φ a} : Finset (Fin k))ᶜ := by simpa using hca
        have hrest_mem := checkOutKids_mem hrEval
        have hrest_zero_at_c : lookupOutCost w n m r a φ rest (φ c) = 0 := by
          refine lookupOutCost_zero w n m r a φ rest (φ c) fun c' sub' hm heq => ?_
          obtain ⟨hc'm, hc'nu⟩ := hrest_mem c' sub' hm
          exact hc'nu ((hMW.2.1 c' c hc'm hcm heq) ▸ List.mem_cons_self)
        have hlookup_self : lookupOutCost w n m r a φ ((c, sub) :: rest) (φ c) = vc := by
          simp [lookupOutCost, hcEval]
        have hlookup_ne : ∀ b : Fin k, b ≠ φ c →
            lookupOutCost w n m r a φ ((c, sub) :: rest) b =
              lookupOutCost w n m r a φ rest b := by
          intro b hne
          simp [lookupOutCost, beq_iff_eq, hne.symm]
        constructor
        · rw [← Finset.add_sum_erase _ _ hcb_not_mem, hlookup_self]
          have hsum_er : ∑ b ∈ ({φ a} : Finset (Fin k))ᶜ.erase (φ c),
              lookupOutCost w n m r a φ ((c, sub) :: rest) b =
              ∑ b ∈ ({φ a} : Finset (Fin k))ᶜ.erase (φ c),
              lookupOutCost w n m r a φ rest b :=
            Finset.sum_congr rfl fun b hb => hlookup_ne b (Finset.ne_of_mem_erase hb)
          rw [hsum_er]
          have hrest_full := Finset.add_sum_erase ({φ a} : Finset (Fin k))ᶜ
            (lookupOutCost w n m r a φ rest) hcb_not_mem
          rw [hrest_zero_at_c, Nat.zero_add] at hrest_full
          rw [hrest_full, ih_sum]
        · intro b hb
          by_cases hbc : b = φ c
          · subst hbc
            rw [hlookup_self]
            have hca' : c ≠ a := fun h => hc_not_used (h ▸ ha_used)
            have hV : ValidPivots n m r [(r, a), (0, c)] := by
              refine ⟨List.cons_ne_nil _ _, by simp [hca'.symm], ?_, hrn, Or.inr ⟨(r, a), List.mem_cons_self, rfl⟩⟩
              intro pc hpc
              rcases List.mem_cons.1 hpc with rfl | hpc'
              · exact ⟨le_refl _, ham⟩
              · rcases List.mem_singleton.1 hpc' with rfl; exact ⟨by omega, hcm⟩
            have hcc := checkCost_sound H hMW hnN (costSize sub) sub (le_refl _) hV hcEval
            simpa [mapPivots] using hcc
          · rw [hlookup_ne b hbc]
            exact ih_bnd b hb

mutual
def refuteSize : RefuteTree → ℕ
  | .branch kids => 1 + childrenSize kids
  | .triple _ _ => 1
  | .rootFail _ _ => 1
  | .inLagFail _ _ => 1
  | .outLagFail _ _ => 1
  | .sub _ => 1

def childrenSize : List RefuteTree → ℕ
  | [] => 0
  | t :: rest => refuteSize t + childrenSize rest
end

theorem refuteSize_le_childrenSize {kt : RefuteTree} {kids : List RefuteTree}
    (hkt : kt ∈ kids) : refuteSize kt ≤ childrenSize kids := by
  induction kids with
  | nil => cases hkt
  | cons hd tl ih =>
    rcases List.mem_cons.1 hkt with rfl | htl
    · simp [childrenSize]
    · exact le_trans (ih htl) (by simp [childrenSize])

theorem MatchesWord.extend_old {k : ℕ} {w : List ℕ} {n m c : ℕ}
    {φ : ℕ → Fin k} {χ : ℕ → Fin k}
    (hMW : MatchesWord w n m φ χ) (hcm : c < m) (hcol : χ (n + 1) = φ c) :
    MatchesWord (c :: w) (n + 1) m φ χ := by
  refine ⟨by simp [hMW.1], hMW.2.1, fun pos h1 hle => ?_⟩
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · have htop : getAt (c :: w) (n + 1) = c := by rw [← hMW.1]; exact getAt_cons_top
    rw [htop]
    exact ⟨hcm, hcol⟩
  · rw [getAt_cons_lt h1 (by rw [hMW.1]; omega)]
    exact hMW.2.2 pos h1 (by omega)

theorem MatchesWord.extend_fresh {k : ℕ} {w : List ℕ} {n m : ℕ}
    {φ : ℕ → Fin k} {χ : ℕ → Fin k}
    (hMW : MatchesWord w n m φ χ) (hfresh : ∀ j < m, χ (n + 1) ≠ φ j) :
    MatchesWord (m :: w) (n + 1) (m + 1) (fun i => if i = m then χ (n + 1) else φ i) χ := by
  refine ⟨by simp [hMW.1], ?_, fun pos h1 hle => ?_⟩
  · intro i j hi hj heq
    by_cases him : i = m <;> by_cases hjm : j = m
    · exact him.trans hjm.symm
    · simp only [him, ↓reduceIte, hjm] at heq
      exact absurd heq (hfresh j (by omega))
    · simp only [him, ↓reduceIte, hjm] at heq
      exact absurd heq.symm (hfresh i (by omega))
    · simp only [him, ↓reduceIte, hjm] at heq
      exact hMW.2.1 i j (by omega) (by omega) heq
  · rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · have htop : getAt (m :: w) (n + 1) = m := by rw [← hMW.1]; exact getAt_cons_top
      rw [htop]
      exact ⟨by omega, by simp⟩
    · rw [getAt_cons_lt h1 (by rw [hMW.1]; omega)]
      have hpos := hMW.2.2 pos h1 (by omega)
      refine ⟨by omega, ?_⟩
      simp [Nat.ne_of_lt hpos.1, hpos.2]

theorem checkRefute_sound_aux {k : ℕ} (hk : 3 ≤ k) {χ : ℕ → Fin k}
    (H : ¬ HasWeakMonoSum k (k * B (k - 1)) χ)
    {okSub : ℕ → List ℕ → ℕ → ℕ → Bool}
    (hSub : ∀ id w n m, okSub id w n m = true → ∀ φ, MatchesWord w n m φ χ → False) :
    ∀ (sz : ℕ) (t : RefuteTree), refuteSize t ≤ sz →
    ∀ (w : List ℕ) (n m : ℕ) (φ : ℕ → Fin k),
      n ≤ 20 → MatchesWord w n m φ χ → checkRefute okSub w n m t = true → False := by
  let N := k * B (k - 1)
  have hN30 : 30 ≤ N := N_ge_30 hk
  intro sz
  induction sz with
  | zero =>
    intro t hsz
    cases t <;> simp [refuteSize] at hsz
  | succ sz ih =>
    intro t hsz w n m φ hn20 hMW hEval
    have hnN : n ≤ N := le_trans hn20 (by omega)
    cases t with
    | sub id =>
      simp only [checkRefute] at hEval
      exact hSub id w n m hEval φ hMW
    | triple x y =>
      simp [checkRefute] at hEval
    | rootFail a ct =>
      simp only [checkRefute] at hEval
      split_ifs at hEval with ham
      · simp only [Nat.blt_eq] at ham
        cases hcEval : checkCost w n m 0 [(0, a)] ct with
        | none => rw [hcEval] at hEval; simp at hEval
        | some v =>
          rw [hcEval] at hEval
          simp only [Nat.ble_eq] at hEval
          have hV : ValidPivots n m 0 [(0, a)] :=
            ⟨List.cons_ne_nil _ _, by simp, fun pc hpc => by
              rcases List.mem_singleton.1 hpc with rfl; exact ⟨le_refl _, ham⟩,
              by omega, Or.inl rfl⟩
          have hcc := checkCost_sound H hMW hnN (costSize ct) ct (le_refl _) hV hcEval
          have hv0 := root_cost_zero (by omega) H (by simpa [mapPivots] using hcc)
          omega
    | inLagFail r cts =>
      simp only [checkRefute] at hEval
      split_ifs at hEval with hcond
      · simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
        obtain ⟨⟨hr1, hrn⟩, hr10⟩ := hcond
        let a := getAt w r
        let mr := b2n (Nat.ble (2 * r) n && getAt w (2 * r) != a)
        let hr := ((List.range' 1 r).filter (fun i => getAt w i == a)).length
        have hget_r := hMW.2.2 r hr1 hrn
        have ham : a < m := hget_r.1
        have hχr : χ r = φ a := hget_r.2
        cases hcEval : checkCostKids w n m r [(0, a)] [a] cts with
        | none => rw [hcEval] at hEval; simp at hEval
        | some v =>
          rw [hcEval] at hEval
          simp only [Nat.ble_eq] at hEval
          change hr ≤ mr + v at hEval
          have hAllUsed : ∀ pc ∈ ([(0, a)] : List (ℕ × ℕ)), pc.2 ∈ [a] := by simp
          have hKidsMem := checkCostKids_mem hcEval
          have hKidsSpec : ∀ c sub, (c, sub) ∈ cts →
              ∀ vc, checkCost w n m r ((r, c) :: [(0, a)]) sub = some vc →
                (patSet N χ (mapPivots φ ((r, c) :: [(0, a)]))).card + vc ≤
                  B (k - ([(0, a)] : List (ℕ × ℕ)).length - 1) := by
            intro c sub hmem vc hvc
            obtain ⟨hcm, hcna⟩ := hKidsMem c sub hmem
            have hne : c ≠ a := fun h => hcna (h ▸ List.mem_cons_self)
            have hV : ValidPivots n m r [(r, c), (0, a)] := by
              refine ⟨List.cons_ne_nil _ _, by simp [hne], ?_, hrn, Or.inr ⟨(r, c), List.mem_cons_self, rfl⟩⟩
              intro pc hpc
              rcases List.mem_cons.1 hpc with rfl | hpc'
              · exact ⟨le_refl _, hcm⟩
              · rcases List.mem_singleton.1 hpc' with rfl; exact ⟨by omega, ham⟩
            have hcc := checkCost_sound H hMW hnN (costSize sub) sub (le_refl _) hV hvc
            have hk2 : k - ([(0, a)] : List (ℕ × ℕ)).length - 1 = k - 2 := by simp; omega
            rw [hk2]
            simpa [mapPivots] using hcc
          obtain ⟨hsum_eq, hsum_bnd⟩ := checkCostKids_sum H hMW hAllUsed (by simp)
            (fun pc hpc => by rcases List.mem_singleton.1 hpc with rfl; exact ham)
            (List.cons_ne_nil _ _) hKidsSpec hcEval
          have hKidsBnd' : ∀ b : Fin k, b ≠ χ r →
              (patSet N χ [(r, b), (0, χ r)]).card + lookupKidCost w n m r [(0, a)] φ cts b ≤ B (k - 2) := by
            intro b hne
            have hb_mem : b ∈ (patColors (mapPivots φ [(0, a)]))ᶜ := by
              simpa [mapPivots, patColors, hχr] using hne
            have hbnd := hsum_bnd b hb_mem
            have hk2 : k - ([(0, a)] : List (ℕ × ℕ)).length - 1 = k - 2 := by simp; omega
            rw [hk2] at hbnd
            simpa [mapPivots, hχr] using hbnd
          have hbud := incoming_lag_budget hk H hr1 hr10 (lookupKidCost w n m r [(0, a)] φ cts) hKidsBnd'
          have hsum_eq' : ∑ b ∈ ({χ r} : Finset (Fin k))ᶜ, lookupKidCost w n m r [(0, a)] φ cts b = v := by
            simpa [mapPivots, patColors, hχr] using hsum_eq
          have hmr_le : mr ≤ if χ (2 * r) = χ r then 0 else 1 := by
            dsimp only [mr, b2n]
            split_ifs with h1 h2
            · simp only [Bool.and_eq_true, Nat.ble_eq, bne_iff_ne, ne_eq] at h1
              have hget_2r := hMW.2.2 (2 * r) (by omega) h1.1
              have hpeq : getAt w (2 * r) = a :=
                hMW.2.1 _ a hget_2r.1 ham (hget_2r.2.symm.trans (h2.trans hχr))
              exact absurd hpeq h1.2
            · omega
            · omega
            · omega
          have hhr_eq : ((Finset.Icc 1 r).filter (fun i => χ i = χ r)).card = hr := by
            have hfilt : (Finset.Icc 1 r).filter (fun i => χ i = χ r) =
                ((List.range' 1 r).filter (fun i => getAt w i == a)).toFinset := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, List.mem_filter,
                beq_iff_eq]
              constructor
              · rintro ⟨⟨hi1, hir⟩, hcol⟩
                have hget_i := hMW.2.2 i hi1 (le_trans hir hrn)
                have hmem : i ∈ List.range' 1 r := List.mem_range'.2 ⟨i - 1, by omega, by omega⟩
                exact ⟨hmem, hMW.2.1 _ a hget_i.1 ham (hget_i.2.symm.trans (hcol.trans hχr))⟩
              · rintro ⟨hmem, heq⟩
                obtain ⟨hi1, hir⟩ := mem_range'_one hmem
                have hget_i := hMW.2.2 i hi1 (by omega)
                refine ⟨⟨hi1, by omega⟩, ?_⟩
                rw [hget_i.2, heq, hχr]
            rw [hfilt, List.toFinset_card_of_nodup]
            exact (range'_pairwise 1 r).nodup.filter _
          omega
    | outLagFail r cts =>
      simp only [checkRefute] at hEval
      split_ifs at hEval with hcond
      · simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
        obtain ⟨⟨hr1, hrn⟩, hr10⟩ := hcond
        let a := getAt w r
        let mr := b2n (Nat.ble (2 * r) n && getAt w (2 * r) != a)
        let forb : ℕ → Bool := fun d => Nat.ble 1 d && Nat.blt d r && (getAt w d == a)
        let cap := maxIndep forb (List.range' 1 r)
        have hget_r := hMW.2.2 r hr1 hrn
        have ham : a < m := hget_r.1
        have hχr : χ r = φ a := hget_r.2
        cases hcEval : checkOutKids w n m r a [a] cts with
        | none => rw [hcEval] at hEval; simp at hEval
        | some v =>
          rw [hcEval] at hEval
          simp only [Nat.ble_eq] at hEval
          change cap ≤ mr + v at hEval
          obtain ⟨hsum_eq, hsum_bnd⟩ := checkOutKids_sum H hMW hr1 hrn hnN ham List.mem_cons_self hcEval
          have hKidsBnd' : ∀ b : Fin k, b ≠ χ r →
              (patSet N χ [(r, χ r), (0, b)]).card + lookupOutCost w n m r a φ cts b ≤ B (k - 2) := by
            intro b hne
            have hb_mem : b ∈ ({φ a} : Finset (Fin k))ᶜ := by simpa [hχr] using hne
            have hbnd := hsum_bnd b hb_mem
            simpa [hχr] using hbnd
          have hbud := outgoing_lag_budget hk H hr1 hr10 (lookupOutCost w n m r a φ cts) hKidsBnd'
          have hsum_eq' : ∑ b ∈ ({χ r} : Finset (Fin k))ᶜ, lookupOutCost w n m r a φ cts b = v := by
            simpa [hχr] using hsum_eq
          have hmr_le : mr ≤ if χ (2 * r) = χ r then 0 else 1 := by
            dsimp only [mr, b2n]
            split_ifs with h1 h2
            · simp only [Bool.and_eq_true, Nat.ble_eq, bne_iff_ne, ne_eq] at h1
              have hget_2r := hMW.2.2 (2 * r) (by omega) h1.1
              have hpeq : getAt w (2 * r) = a :=
                hMW.2.1 _ a hget_2r.1 ham (hget_2r.2.symm.trans (h2.trans hχr))
              exact absurd hpeq h1.2
            · omega
            · omega
            · omega
          have hforb_eq : (fun d => decide (1 ≤ d ∧ d < r ∧ χ d = χ r)) = forb := by
            funext d
            apply Bool.eq_iff_iff.2
            simp only [forb, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq, decide_eq_true_eq]
            constructor
            · rintro ⟨h1, hlt, hcol⟩
              have hget_d := hMW.2.2 d h1 (le_trans (le_of_lt hlt) hrn)
              exact ⟨⟨h1, hlt⟩, hMW.2.1 _ a hget_d.1 ham (hget_d.2.symm.trans (hcol.trans hχr))⟩
            · rintro ⟨⟨h1, hlt⟩, heq⟩
              have hget_d := hMW.2.2 d h1 (le_trans (le_of_lt hlt) hrn)
              exact ⟨h1, hlt, by rw [hget_d.2, heq, hχr]⟩
          rw [hforb_eq] at hbud
          change (if χ (2 * r) = χ r then 0 else 1) + 1 + ∑ b ∈ ({χ r} : Finset (Fin k))ᶜ,
            lookupOutCost w n m r a φ cts b ≤ cap at hbud
          omega
    | branch kids =>
      simp only [checkRefute, Bool.and_eq_true, Nat.blt_eq] at hEval
      obtain ⟨hn_lt, hkids⟩ := hEval
      have hKidsSpec : ∀ k_t ∈ kids, ∀ (w' : List ℕ) (n' m' : ℕ) (φ' : ℕ → Fin k),
          n' ≤ 20 → MatchesWord w' n' m' φ' χ → checkRefute okSub w' n' m' k_t = true → False := by
        intro kt hkt w' n' m' φ' hn' hMW' hkEval
        have hle_sz : refuteSize kt ≤ sz := by
          have hmem_sz := refuteSize_le_childrenSize hkt
          simp only [refuteSize] at hsz
          omega
        exact ih kt hle_sz w' n' m' φ' hn' hMW' hkEval
      clear ih hsz
      suffices hwalk : ∀ (l : List RefuteTree) (c : ℕ),
          (∀ kt ∈ l, ∀ (w' : List ℕ) (n' m' : ℕ) (φ' : ℕ → Fin k),
            n' ≤ 20 → MatchesWord w' n' m' φ' χ → checkRefute okSub w' n' m' kt = true → False) →
          c ≤ m → (∀ j < c, χ (n + 1) ≠ φ j) →
          checkChildren okSub w n m c l = true → False by
        exact hwalk kids 0 hKidsSpec (Nat.zero_le _) (fun j hj => by omega) hkids
      intro l c hlspec hcm hprev hcEval
      induction l generalizing c with
      | nil =>
        simp only [checkChildren, beq_iff_eq] at hcEval
        omega
      | cons hd tl ihr =>
        simp only [checkChildren, Bool.and_eq_true] at hcEval
        obtain ⟨hhead, htail⟩ := hcEval
        by_cases hlt : c < m
        · by_cases hhit : χ (n + 1) = φ c
          · cases hd with
            | triple x y =>
              simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hhead
              obtain ⟨⟨⟨⟨⟨_, hx0⟩, hxy⟩, hsum⟩, hwx⟩, hwy⟩ := hhead
              have hgx := hMW.2.2 x hx0 (by omega)
              have hgy := hMW.2.2 y (by omega) (by omega)
              have hcx : χ x = χ (n + 1) := by rw [hgx.2, hwx, hhit]
              have hcy : χ y = χ (n + 1) := by rw [hgy.2, hwy, hhit]
              exact H ⟨x, y, hx0, hxy, by omega, hcx.trans hcy.symm, by rw [hsum]; exact hcx.symm⟩
            | _ =>
              have hne_cm : (c == m) = false := beq_false_of_ne (by omega)
              dsimp only at hhead
              rw [hne_cm] at hhead
              simp only [Bool.false_eq_true, ↓reduceIte] at hhead
              exact hlspec _ List.mem_cons_self (c :: w) (n + 1) m φ (by omega)
                (hMW.extend_old hlt hhit) hhead
          · refine ihr (c + 1) (fun kt hm => hlspec kt (List.mem_cons_of_mem _ hm)) (by omega)
              (fun j hj => by
                rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
                · exact hprev j hj'
                · exact hhit) htail
        · have hc_eq : c = m := by omega
          subst hc_eq
          cases hd with
          | triple x y =>
            simp only [Bool.and_eq_true, Nat.blt_eq] at hhead
            omega
          | _ =>
            dsimp only at hhead
            simp only [beq_self_eq_true, ↓reduceIte] at hhead
            exact hlspec _ List.mem_cons_self (c :: w) (n + 1) (c + 1)
              (fun i => if i = c then χ (n + 1) else φ i) (by omega)
              (hMW.extend_fresh hprev) hhead

theorem weakSchur_lt_of_tree {k : ℕ} (hk : 3 ≤ k) {χ : ℕ → Fin k}
    (H : ¬ HasWeakMonoSum k (k * B (k - 1)) χ)
    {okSub : ℕ → List ℕ → ℕ → ℕ → Bool} {t : RefuteTree}
    (hSub : ∀ id w n m, okSub id w n m = true → ∀ φ, MatchesWord w n m φ χ → False)
    (hTree : checkRefute okSub [] 0 0 t = true) : False := by
  have hMW0 : MatchesWord [] 0 0 (fun _ => ⟨0, by omega⟩) χ :=
    ⟨rfl, fun _ _ hi => by omega, fun _ h1 h0 => by omega⟩
  exact checkRefute_sound_aux hk H hSub (refuteSize t) t (le_refl _) [] 0 0 _ (by omega) hMW0 hTree

/-! ### Embedded finite refutation certificate (generated by gen_lean_cert.py) -/

private abbrev cE (x : ℕ) : CostTree := .mk x true []
private abbrev c0 (x : ℕ) (k : List (ℕ × CostTree)) : CostTree := .mk x false k
private abbrev c1 (x : ℕ) (k : List (ℕ × CostTree)) : CostTree := .mk x true k
private abbrev rB (k : List RefuteTree) : RefuteTree := .branch k
private abbrev rT (x y : ℕ) : RefuteTree := .triple x y
private abbrev rR (a : ℕ) (c : CostTree) : RefuteTree := .rootFail a c
private abbrev rI (r : ℕ) (c : List (ℕ × CostTree)) : RefuteTree := .inLagFail r c
private abbrev rO (r : ℕ) (c : List (ℕ × CostTree)) : RefuteTree := .outLagFail r c
private abbrev rS (i : ℕ) : RefuteTree := .sub i

private def okRootSub (id : ℕ) (w : List ℕ) (n m : ℕ) : Bool :=
  (cond (Nat.blt id 257) (cond (Nat.blt id 128) (cond (Nat.blt id 64) (cond (Nat.blt id 32) (cond (Nat.blt id 16) (cond (Nat.blt id 8) (cond (Nat.blt id 4) (cond (Nat.blt id 2) (cond (Nat.blt id 1) ((id==0)&&(w==[4,0,2,1,3,2,0,1,1,0,1,0,0])&&(n==13)&&(m==5)) ((id==1)&&(w==[2,0,2,1,3,2,0,1,1,0,1,0,0])&&(n==13)&&(m==4))) (cond (Nat.blt id 3) ((id==2)&&(w==[0,2,1,3,2,0,1,1,0,1,0,0])&&(n==12)&&(m==4)) ((id==3)&&(w==[4,3,0,3,1,3,2,0,1,1,0,1,0,0])&&(n==14)&&(m==5)))) (cond (Nat.blt id 6) (cond (Nat.blt id 5) ((id==4)&&(w==[1,3,0,3,1,3,2,0,1,1,0,1,0,0])&&(n==14)&&(m==4)) ((id==5)&&(w==[3,0,3,1,3,2,0,1,1,0,1,0,0])&&(n==13)&&(m==4))) (cond (Nat.blt id 7) ((id==6)&&(w==[5,0,4,1,3,2,0,1,1,0,1,0,0])&&(n==13)&&(m==6)) ((id==7)&&(w==[2,0,4,1,3,2,0,1,1,0,1,0,0])&&(n==13)&&(m==5))))) (cond (Nat.blt id 12) (cond (Nat.blt id 10) (cond (Nat.blt id 9) ((id==8)&&(w==[3,0,4,1,3,2,0,1,1,0,1,0,0])&&(n==13)&&(m==5)) ((id==9)&&(w==[4,0,4,1,3,2,0,1,1,0,1,0,0])&&(n==13)&&(m==5))) (cond (Nat.blt id 11) ((id==10)&&(w==[3,1,3,2,0,1,1,0,1,0,0])&&(n==11)&&(m==4)) ((id==11)&&(w==[1,3,2,0,1,1,0,1,0,0])&&(n==10)&&(m==4)))) (cond (Nat.blt id 14) (cond (Nat.blt id 13) ((id==12)&&(w==[1,0,2,2,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==3)) ((id==13)&&(w==[1,1,2,2,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==3))) (cond (Nat.blt id 15) ((id==14)&&(w==[1,3,2,2,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)) ((id==15)&&(w==[0,2,2,0,2,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==3)))))) (cond (Nat.blt id 24) (cond (Nat.blt id 20) (cond (Nat.blt id 18) (cond (Nat.blt id 17) ((id==16)&&(w==[2,2,2,0,2,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==3)) ((id==17)&&(w==[4,1,0,3,2,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5))) (cond (Nat.blt id 19) ((id==18)&&(w==[1,1,0,3,2,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4)) ((id==19)&&(w==[2,1,0,3,2,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4)))) (cond (Nat.blt id 22) (cond (Nat.blt id 21) ((id==20)&&(w==[4,2,0,3,2,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==21)&&(w==[1,2,0,3,2,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4))) (cond (Nat.blt id 23) ((id==22)&&(w==[2,0,3,2,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)) ((id==23)&&(w==[2,0,1,1,3,2,0,2,2,0,1,1,1,0,1,0,0])&&(n==17)&&(m==4))))) (cond (Nat.blt id 28) (cond (Nat.blt id 26) (cond (Nat.blt id 25) ((id==24)&&(w==[4,1,1,3,2,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==25)&&(w==[1,1,1,3,2,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4))) (cond (Nat.blt id 27) ((id==26)&&(w==[2,1,1,3,2,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4)) ((id==27)&&(w==[1,1,3,2,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)))) (cond (Nat.blt id 30) (cond (Nat.blt id 29) ((id==28)&&(w==[0,1,2,3,2,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4)) ((id==29)&&(w==[1,2,3,2,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4))) (cond (Nat.blt id 31) ((id==30)&&(w==[0,3,2,0,2,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==4)) ((id==31)&&(w==[1,3,2,0,2,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==4))))))) (cond (Nat.blt id 48) (cond (Nat.blt id 40) (cond (Nat.blt id 36) (cond (Nat.blt id 34) (cond (Nat.blt id 33) ((id==32)&&(w==[3,2,0,2,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==4)) ((id==33)&&(w==[4,0,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 35) ((id==34)&&(w==[1,0,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)) ((id==35)&&(w==[2,0,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)))) (cond (Nat.blt id 38) (cond (Nat.blt id 37) ((id==36)&&(w==[1,1,1,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4)) ((id==37)&&(w==[1,2,1,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4))) (cond (Nat.blt id 39) ((id==38)&&(w==[1,3,1,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4)) ((id==39)&&(w==[1,4,1,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5))))) (cond (Nat.blt id 44) (cond (Nat.blt id 42) (cond (Nat.blt id 41) ((id==40)&&(w==[4,1,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==41)&&(w==[1,1,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4))) (cond (Nat.blt id 43) ((id==42)&&(w==[2,1,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)) ((id==43)&&(w==[4,2,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)))) (cond (Nat.blt id 46) (cond (Nat.blt id 45) ((id==44)&&(w==[1,2,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)) ((id==45)&&(w==[3,2,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4))) (cond (Nat.blt id 47) ((id==46)&&(w==[4,3,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==47)&&(w==[1,3,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)))))) (cond (Nat.blt id 56) (cond (Nat.blt id 52) (cond (Nat.blt id 50) (cond (Nat.blt id 49) ((id==48)&&(w==[1,1,4,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==49)&&(w==[1,5,4,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==6))) (cond (Nat.blt id 51) ((id==50)&&(w==[2,4,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==51)&&(w==[3,4,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)))) (cond (Nat.blt id 54) (cond (Nat.blt id 53) ((id==52)&&(w==[5,4,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==53)&&(w==[4,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5))) (cond (Nat.blt id 55) ((id==54)&&(w==[0,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==4)) ((id==55)&&(w==[1,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==4))))) (cond (Nat.blt id 60) (cond (Nat.blt id 58) (cond (Nat.blt id 57) ((id==56)&&(w==[3,2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==4)) ((id==57)&&(w==[1,1,0,3,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4))) (cond (Nat.blt id 59) ((id==58)&&(w==[1,2,0,3,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4)) ((id==59)&&(w==[1,3,0,3,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4)))) (cond (Nat.blt id 62) (cond (Nat.blt id 61) ((id==60)&&(w==[1,4,0,3,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==61)&&(w==[4,0,3,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 63) ((id==62)&&(w==[1,0,3,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)) ((id==63)&&(w==[2,0,3,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)))))))) (cond (Nat.blt id 96) (cond (Nat.blt id 80) (cond (Nat.blt id 72) (cond (Nat.blt id 68) (cond (Nat.blt id 66) (cond (Nat.blt id 65) ((id==64)&&(w==[0,3,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==4)) ((id==65)&&(w==[1,1,0,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5))) (cond (Nat.blt id 67) ((id==66)&&(w==[1,2,0,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==67)&&(w==[1,3,0,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)))) (cond (Nat.blt id 70) (cond (Nat.blt id 69) ((id==68)&&(w==[1,4,0,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==69)&&(w==[1,5,0,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==6))) (cond (Nat.blt id 71) ((id==70)&&(w==[5,0,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==71)&&(w==[1,0,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))))) (cond (Nat.blt id 76) (cond (Nat.blt id 74) (cond (Nat.blt id 73) ((id==72)&&(w==[2,0,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==73)&&(w==[3,0,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 75) ((id==74)&&(w==[1,1,1,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==75)&&(w==[1,2,1,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)))) (cond (Nat.blt id 78) (cond (Nat.blt id 77) ((id==76)&&(w==[1,3,1,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==77)&&(w==[1,4,1,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5))) (cond (Nat.blt id 79) ((id==78)&&(w==[1,5,1,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==6)) ((id==79)&&(w==[5,1,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)))))) (cond (Nat.blt id 88) (cond (Nat.blt id 84) (cond (Nat.blt id 82) (cond (Nat.blt id 81) ((id==80)&&(w==[1,1,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==81)&&(w==[2,1,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 83) ((id==82)&&(w==[3,1,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==83)&&(w==[4,1,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)))) (cond (Nat.blt id 86) (cond (Nat.blt id 85) ((id==84)&&(w==[1,1,2,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==85)&&(w==[1,3,2,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5))) (cond (Nat.blt id 87) ((id==86)&&(w==[1,4,2,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==87)&&(w==[1,5,2,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==6))))) (cond (Nat.blt id 92) (cond (Nat.blt id 90) (cond (Nat.blt id 89) ((id==88)&&(w==[5,2,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==89)&&(w==[1,2,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 91) ((id==90)&&(w==[3,2,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==91)&&(w==[4,2,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)))) (cond (Nat.blt id 94) (cond (Nat.blt id 93) ((id==92)&&(w==[5,3,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==93)&&(w==[1,3,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 95) ((id==94)&&(w==[2,3,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==95)&&(w==[3,3,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))))))) (cond (Nat.blt id 112) (cond (Nat.blt id 104) (cond (Nat.blt id 100) (cond (Nat.blt id 98) (cond (Nat.blt id 97) ((id==96)&&(w==[1,1,5,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==6)) ((id==97)&&(w==[1,2,5,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==6))) (cond (Nat.blt id 99) ((id==98)&&(w==[1,3,5,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==6)) ((id==99)&&(w==[1,4,5,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==6)))) (cond (Nat.blt id 102) (cond (Nat.blt id 101) ((id==100)&&(w==[1,6,5,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==7)) ((id==101)&&(w==[6,5,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==7))) (cond (Nat.blt id 103) ((id==102)&&(w==[1,5,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==103)&&(w==[2,5,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))))) (cond (Nat.blt id 108) (cond (Nat.blt id 106) (cond (Nat.blt id 105) ((id==104)&&(w==[3,5,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==105)&&(w==[4,5,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))) (cond (Nat.blt id 107) ((id==106)&&(w==[0,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)) ((id==107)&&(w==[5,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)))) (cond (Nat.blt id 110) (cond (Nat.blt id 109) ((id==108)&&(w==[2,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)) ((id==109)&&(w==[3,4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5))) (cond (Nat.blt id 111) ((id==110)&&(w==[4,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==5)) ((id==111)&&(w==[2,3,0,2,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==4)))))) (cond (Nat.blt id 120) (cond (Nat.blt id 116) (cond (Nat.blt id 114) (cond (Nat.blt id 113) ((id==112)&&(w==[2,0,2,2,0,1,1,1,0,1,0,0])&&(n==12)&&(m==3)) ((id==113)&&(w==[0,1,1,0,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==3))) (cond (Nat.blt id 115) ((id==114)&&(w==[0,1,2,0,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==3)) ((id==115)&&(w==[2,0,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==3)))) (cond (Nat.blt id 118) (cond (Nat.blt id 117) ((id==116)&&(w==[1,1,0,2,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==3)) ((id==117)&&(w==[0,1,1,2,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==3))) (cond (Nat.blt id 119) ((id==118)&&(w==[0,1,2,2,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==3)) ((id==119)&&(w==[4,2,2,0,1,3,2,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==19)&&(m==5))))) (cond (Nat.blt id 124) (cond (Nat.blt id 122) (cond (Nat.blt id 121) ((id==120)&&(w==[0,2,2,0,1,3,2,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==19)&&(m==4)) ((id==121)&&(w==[2,0,1,3,2,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==17)&&(m==4))) (cond (Nat.blt id 123) ((id==122)&&(w==[1,1,3,2,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4)) ((id==123)&&(w==[4,1,3,2,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)))) (cond (Nat.blt id 126) (cond (Nat.blt id 125) ((id==124)&&(w==[2,1,3,2,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4)) ((id==125)&&(w==[1,3,2,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4))) (cond (Nat.blt id 127) ((id==126)&&(w==[0,2,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==3)) ((id==127)&&(w==[1,2,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==3))))))))) (cond (Nat.blt id 192) (cond (Nat.blt id 160) (cond (Nat.blt id 144) (cond (Nat.blt id 136) (cond (Nat.blt id 132) (cond (Nat.blt id 130) (cond (Nat.blt id 129) ((id==128)&&(w==[2,2,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==3)) ((id==129)&&(w==[4,1,0,3,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5))) (cond (Nat.blt id 131) ((id==130)&&(w==[1,1,0,3,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4)) ((id==131)&&(w==[2,1,0,3,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4)))) (cond (Nat.blt id 134) (cond (Nat.blt id 133) ((id==132)&&(w==[2,2,0,1,1,3,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==18)&&(m==4)) ((id==133)&&(w==[1,1,3,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4))) (cond (Nat.blt id 135) ((id==134)&&(w==[0,1,2,3,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4)) ((id==135)&&(w==[1,2,3,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4))))) (cond (Nat.blt id 140) (cond (Nat.blt id 138) (cond (Nat.blt id 137) ((id==136)&&(w==[0,3,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==4)) ((id==137)&&(w==[1,3,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==4))) (cond (Nat.blt id 139) ((id==138)&&(w==[2,3,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==4)) ((id==139)&&(w==[0,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==3)))) (cond (Nat.blt id 142) (cond (Nat.blt id 141) ((id==140)&&(w==[3,2,2,2,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==4)) ((id==141)&&(w==[2,2,2,0,1,1,1,0,1,0,0])&&(n==11)&&(m==3))) (cond (Nat.blt id 143) ((id==142)&&(w==[1,0,2,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)) ((id==143)&&(w==[2,0,2,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)))))) (cond (Nat.blt id 152) (cond (Nat.blt id 148) (cond (Nat.blt id 146) (cond (Nat.blt id 145) ((id==144)&&(w==[0,1,1,2,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4)) ((id==145)&&(w==[2,1,2,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4))) (cond (Nat.blt id 147) ((id==146)&&(w==[1,1,2,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)) ((id==147)&&(w==[0,1,2,2,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4)))) (cond (Nat.blt id 150) (cond (Nat.blt id 149) ((id==148)&&(w==[1,2,2,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)) ((id==149)&&(w==[2,2,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==4))) (cond (Nat.blt id 151) ((id==150)&&(w==[0,2,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==4)) ((id==151)&&(w==[1,0,3,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4))))) (cond (Nat.blt id 156) (cond (Nat.blt id 154) (cond (Nat.blt id 153) ((id==152)&&(w==[2,0,3,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)) ((id==153)&&(w==[1,1,3,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4))) (cond (Nat.blt id 155) ((id==154)&&(w==[2,1,3,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)) ((id==155)&&(w==[1,3,3,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)))) (cond (Nat.blt id 158) (cond (Nat.blt id 157) ((id==156)&&(w==[1,4,3,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==157)&&(w==[2,3,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==4))) (cond (Nat.blt id 159) ((id==158)&&(w==[4,3,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)) ((id==159)&&(w==[1,0,4,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))))))) (cond (Nat.blt id 176) (cond (Nat.blt id 168) (cond (Nat.blt id 164) (cond (Nat.blt id 162) (cond (Nat.blt id 161) ((id==160)&&(w==[2,0,4,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==161)&&(w==[0,1,1,4,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5))) (cond (Nat.blt id 163) ((id==162)&&(w==[2,1,4,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==163)&&(w==[1,1,4,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)))) (cond (Nat.blt id 166) (cond (Nat.blt id 165) ((id==164)&&(w==[0,1,2,4,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==165)&&(w==[1,2,4,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 167) ((id==166)&&(w==[0,1,3,4,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==167)&&(w==[1,3,4,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))))) (cond (Nat.blt id 172) (cond (Nat.blt id 170) (cond (Nat.blt id 169) ((id==168)&&(w==[0,1,5,4,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==6)) ((id==169)&&(w==[1,5,4,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))) (cond (Nat.blt id 171) ((id==170)&&(w==[5,4,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)) ((id==171)&&(w==[4,4,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)))) (cond (Nat.blt id 174) (cond (Nat.blt id 173) ((id==172)&&(w==[2,4,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)) ((id==173)&&(w==[2,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==4))) (cond (Nat.blt id 175) ((id==174)&&(w==[4,2,0,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==5)) ((id==175)&&(w==[1,1,0,2,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4)))))) (cond (Nat.blt id 184) (cond (Nat.blt id 180) (cond (Nat.blt id 178) (cond (Nat.blt id 177) ((id==176)&&(w==[1,2,0,2,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4)) ((id==177)&&(w==[1,3,0,2,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4))) (cond (Nat.blt id 179) ((id==178)&&(w==[1,4,0,2,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==179)&&(w==[4,0,2,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)))) (cond (Nat.blt id 182) (cond (Nat.blt id 181) ((id==180)&&(w==[1,0,2,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)) ((id==181)&&(w==[2,0,2,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4))) (cond (Nat.blt id 183) ((id==182)&&(w==[1,1,3,2,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4)) ((id==183)&&(w==[1,3,2,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4))))) (cond (Nat.blt id 188) (cond (Nat.blt id 186) (cond (Nat.blt id 185) ((id==184)&&(w==[0,2,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==4)) ((id==185)&&(w==[4,0,3,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 187) ((id==186)&&(w==[1,0,3,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)) ((id==187)&&(w==[3,0,3,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)))) (cond (Nat.blt id 190) (cond (Nat.blt id 189) ((id==188)&&(w==[0,3,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==4)) ((id==189)&&(w==[1,1,0,4,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5))) (cond (Nat.blt id 191) ((id==190)&&(w==[1,2,0,4,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==191)&&(w==[1,3,0,4,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)))))))) (cond (Nat.blt id 224) (cond (Nat.blt id 208) (cond (Nat.blt id 200) (cond (Nat.blt id 196) (cond (Nat.blt id 194) (cond (Nat.blt id 193) ((id==192)&&(w==[1,4,0,4,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==193)&&(w==[1,5,0,4,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==6))) (cond (Nat.blt id 195) ((id==194)&&(w==[5,0,4,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==195)&&(w==[1,0,4,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)))) (cond (Nat.blt id 198) (cond (Nat.blt id 197) ((id==196)&&(w==[2,0,4,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==197)&&(w==[3,0,4,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 199) ((id==198)&&(w==[1,1,3,4,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==199)&&(w==[1,3,4,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))))) (cond (Nat.blt id 204) (cond (Nat.blt id 202) (cond (Nat.blt id 201) ((id==200)&&(w==[0,4,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)) ((id==201)&&(w==[4,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==5))) (cond (Nat.blt id 203) ((id==202)&&(w==[2,3,0,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==4)) ((id==203)&&(w==[5,0,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)))) (cond (Nat.blt id 206) (cond (Nat.blt id 205) ((id==204)&&(w==[1,0,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==205)&&(w==[2,0,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 207) ((id==206)&&(w==[3,0,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==207)&&(w==[4,0,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)))))) (cond (Nat.blt id 216) (cond (Nat.blt id 212) (cond (Nat.blt id 210) (cond (Nat.blt id 209) ((id==208)&&(w==[5,1,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==209)&&(w==[1,1,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 211) ((id==210)&&(w==[2,1,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==211)&&(w==[3,1,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)))) (cond (Nat.blt id 214) (cond (Nat.blt id 213) ((id==212)&&(w==[4,1,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==213)&&(w==[5,3,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))) (cond (Nat.blt id 215) ((id==214)&&(w==[1,3,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==215)&&(w==[2,3,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))))) (cond (Nat.blt id 220) (cond (Nat.blt id 218) (cond (Nat.blt id 217) ((id==216)&&(w==[3,3,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==217)&&(w==[4,3,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 219) ((id==218)&&(w==[5,4,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==219)&&(w==[1,4,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)))) (cond (Nat.blt id 222) (cond (Nat.blt id 221) ((id==220)&&(w==[2,4,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==221)&&(w==[3,4,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 223) ((id==222)&&(w==[6,5,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==7)) ((id==223)&&(w==[1,5,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))))))) (cond (Nat.blt id 240) (cond (Nat.blt id 232) (cond (Nat.blt id 228) (cond (Nat.blt id 226) (cond (Nat.blt id 225) ((id==224)&&(w==[2,5,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==225)&&(w==[3,5,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))) (cond (Nat.blt id 227) ((id==226)&&(w==[4,5,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==227)&&(w==[2,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)))) (cond (Nat.blt id 230) (cond (Nat.blt id 229) ((id==228)&&(w==[5,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)) ((id==229)&&(w==[4,2,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5))) (cond (Nat.blt id 231) ((id==230)&&(w==[5,0,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==231)&&(w==[1,0,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))))) (cond (Nat.blt id 236) (cond (Nat.blt id 234) (cond (Nat.blt id 233) ((id==232)&&(w==[2,0,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==233)&&(w==[3,0,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 235) ((id==234)&&(w==[4,0,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==235)&&(w==[5,1,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)))) (cond (Nat.blt id 238) (cond (Nat.blt id 237) ((id==236)&&(w==[1,1,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==237)&&(w==[2,1,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 239) ((id==238)&&(w==[3,1,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==239)&&(w==[4,1,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)))))) (cond (Nat.blt id 248) (cond (Nat.blt id 244) (cond (Nat.blt id 242) (cond (Nat.blt id 241) ((id==240)&&(w==[5,2,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==241)&&(w==[1,2,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 243) ((id==242)&&(w==[3,2,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==243)&&(w==[4,2,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)))) (cond (Nat.blt id 246) (cond (Nat.blt id 245) ((id==244)&&(w==[5,3,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==245)&&(w==[1,3,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 247) ((id==246)&&(w==[2,3,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==247)&&(w==[3,3,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))))) (cond (Nat.blt id 252) (cond (Nat.blt id 250) (cond (Nat.blt id 249) ((id==248)&&(w==[4,3,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==249)&&(w==[5,4,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))) (cond (Nat.blt id 251) ((id==250)&&(w==[1,4,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==251)&&(w==[2,4,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)))) (cond (Nat.blt id 254) (cond (Nat.blt id 253) ((id==252)&&(w==[6,5,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==7)) ((id==253)&&(w==[1,5,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))) (cond (Nat.blt id 255) ((id==254)&&(w==[2,5,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) (cond (Nat.blt id 256) ((id==255)&&(w==[3,5,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==256)&&(w==[4,5,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))))))))))) (cond (Nat.blt id 386) (cond (Nat.blt id 321) (cond (Nat.blt id 289) (cond (Nat.blt id 273) (cond (Nat.blt id 265) (cond (Nat.blt id 261) (cond (Nat.blt id 259) (cond (Nat.blt id 258) ((id==257)&&(w==[4,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)) ((id==258)&&(w==[5,3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6))) (cond (Nat.blt id 260) ((id==259)&&(w==[5,0,4,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==260)&&(w==[1,0,4,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)))) (cond (Nat.blt id 263) (cond (Nat.blt id 262) ((id==261)&&(w==[2,0,4,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==262)&&(w==[3,0,4,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 264) ((id==263)&&(w==[4,0,4,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==264)&&(w==[6,0,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==7))))) (cond (Nat.blt id 269) (cond (Nat.blt id 267) (cond (Nat.blt id 266) ((id==265)&&(w==[1,0,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==266)&&(w==[2,0,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))) (cond (Nat.blt id 268) ((id==267)&&(w==[3,0,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==268)&&(w==[4,0,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)))) (cond (Nat.blt id 271) (cond (Nat.blt id 270) ((id==269)&&(w==[5,0,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==270)&&(w==[6,1,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==7))) (cond (Nat.blt id 272) ((id==271)&&(w==[1,1,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==272)&&(w==[2,1,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)))))) (cond (Nat.blt id 281) (cond (Nat.blt id 277) (cond (Nat.blt id 275) (cond (Nat.blt id 274) ((id==273)&&(w==[3,1,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==274)&&(w==[4,1,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))) (cond (Nat.blt id 276) ((id==275)&&(w==[5,1,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==276)&&(w==[6,2,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==7)))) (cond (Nat.blt id 279) (cond (Nat.blt id 278) ((id==277)&&(w==[1,2,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==278)&&(w==[3,2,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))) (cond (Nat.blt id 280) ((id==279)&&(w==[4,2,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==280)&&(w==[5,2,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))))) (cond (Nat.blt id 285) (cond (Nat.blt id 283) (cond (Nat.blt id 282) ((id==281)&&(w==[6,3,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==7)) ((id==282)&&(w==[1,3,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))) (cond (Nat.blt id 284) ((id==283)&&(w==[2,3,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==284)&&(w==[3,3,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)))) (cond (Nat.blt id 287) (cond (Nat.blt id 286) ((id==285)&&(w==[4,3,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==286)&&(w==[5,3,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))) (cond (Nat.blt id 288) ((id==287)&&(w==[6,4,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==7)) ((id==288)&&(w==[1,4,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))))))) (cond (Nat.blt id 305) (cond (Nat.blt id 297) (cond (Nat.blt id 293) (cond (Nat.blt id 291) (cond (Nat.blt id 290) ((id==289)&&(w==[2,4,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==290)&&(w==[3,4,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))) (cond (Nat.blt id 292) ((id==291)&&(w==[4,4,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==292)&&(w==[7,6,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==8)))) (cond (Nat.blt id 295) (cond (Nat.blt id 294) ((id==293)&&(w==[1,6,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==7)) ((id==294)&&(w==[2,6,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==7))) (cond (Nat.blt id 296) ((id==295)&&(w==[3,6,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==7)) ((id==296)&&(w==[4,6,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==7))))) (cond (Nat.blt id 301) (cond (Nat.blt id 299) (cond (Nat.blt id 298) ((id==297)&&(w==[5,6,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==7)) ((id==298)&&(w==[2,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6))) (cond (Nat.blt id 300) ((id==299)&&(w==[6,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==7)) ((id==300)&&(w==[4,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)))) (cond (Nat.blt id 303) (cond (Nat.blt id 302) ((id==301)&&(w==[5,5,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)) ((id==302)&&(w==[3,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==5))) (cond (Nat.blt id 304) ((id==303)&&(w==[4,4,0,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==5)) ((id==304)&&(w==[4,0,3,2,0,1,1,1,0,1,0,0])&&(n==12)&&(m==5)))))) (cond (Nat.blt id 313) (cond (Nat.blt id 309) (cond (Nat.blt id 307) (cond (Nat.blt id 306) ((id==305)&&(w==[2,0,3,2,0,1,1,1,0,1,0,0])&&(n==12)&&(m==4)) ((id==306)&&(w==[0,1,1,0,2,2,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4))) (cond (Nat.blt id 308) ((id==307)&&(w==[1,1,0,2,2,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)) ((id==308)&&(w==[1,2,0,2,2,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)))) (cond (Nat.blt id 311) (cond (Nat.blt id 310) ((id==309)&&(w==[0,1,3,0,2,2,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4)) ((id==310)&&(w==[1,3,0,2,2,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4))) (cond (Nat.blt id 312) ((id==311)&&(w==[0,1,4,0,2,2,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==312)&&(w==[1,4,0,2,2,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))))) (cond (Nat.blt id 317) (cond (Nat.blt id 315) (cond (Nat.blt id 314) ((id==313)&&(w==[4,0,2,2,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)) ((id==314)&&(w==[0,1,1,2,2,2,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4))) (cond (Nat.blt id 316) ((id==315)&&(w==[1,1,2,2,2,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)) ((id==316)&&(w==[0,2,2,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==4)))) (cond (Nat.blt id 319) (cond (Nat.blt id 318) ((id==317)&&(w==[2,2,2,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==4)) ((id==318)&&(w==[4,1,0,2,3,2,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5))) (cond (Nat.blt id 320) ((id==319)&&(w==[1,1,0,2,3,2,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4)) ((id==320)&&(w==[1,0,2,3,2,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)))))))) (cond (Nat.blt id 353) (cond (Nat.blt id 337) (cond (Nat.blt id 329) (cond (Nat.blt id 325) (cond (Nat.blt id 323) (cond (Nat.blt id 322) ((id==321)&&(w==[2,3,2,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==4)) ((id==322)&&(w==[1,1,0,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 324) ((id==323)&&(w==[1,2,0,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==324)&&(w==[1,3,0,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)))) (cond (Nat.blt id 327) (cond (Nat.blt id 326) ((id==325)&&(w==[1,4,0,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==326)&&(w==[1,5,0,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))) (cond (Nat.blt id 328) ((id==327)&&(w==[5,0,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)) ((id==328)&&(w==[1,0,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5))))) (cond (Nat.blt id 333) (cond (Nat.blt id 331) (cond (Nat.blt id 330) ((id==329)&&(w==[2,0,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)) ((id==330)&&(w==[3,0,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5))) (cond (Nat.blt id 332) ((id==331)&&(w==[1,0,2,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==332)&&(w==[0,1,1,2,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)))) (cond (Nat.blt id 335) (cond (Nat.blt id 334) ((id==333)&&(w==[1,1,2,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==334)&&(w==[0,1,3,2,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5))) (cond (Nat.blt id 336) ((id==335)&&(w==[1,3,2,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==336)&&(w==[0,1,4,2,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)))))) (cond (Nat.blt id 345) (cond (Nat.blt id 341) (cond (Nat.blt id 339) (cond (Nat.blt id 338) ((id==337)&&(w==[1,4,2,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==338)&&(w==[0,1,5,2,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==6))) (cond (Nat.blt id 340) ((id==339)&&(w==[1,5,2,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==340)&&(w==[2,2,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)))) (cond (Nat.blt id 343) (cond (Nat.blt id 342) ((id==341)&&(w==[5,2,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)) ((id==342)&&(w==[1,2,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5))) (cond (Nat.blt id 344) ((id==343)&&(w==[3,2,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)) ((id==344)&&(w==[4,2,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5))))) (cond (Nat.blt id 349) (cond (Nat.blt id 347) (cond (Nat.blt id 346) ((id==345)&&(w==[0,4,2,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==5)) ((id==346)&&(w==[4,2,3,2,0,1,1,1,0,1,0,0])&&(n==12)&&(m==5))) (cond (Nat.blt id 348) ((id==347)&&(w==[1,1,1,0,3,3,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4)) ((id==348)&&(w==[1,1,0,3,3,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)))) (cond (Nat.blt id 351) (cond (Nat.blt id 350) ((id==349)&&(w==[1,1,3,0,3,3,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==4)) ((id==350)&&(w==[1,3,0,3,3,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4))) (cond (Nat.blt id 352) ((id==351)&&(w==[1,0,3,3,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==4)) ((id==352)&&(w==[3,0,3,3,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==4))))))) (cond (Nat.blt id 369) (cond (Nat.blt id 361) (cond (Nat.blt id 357) (cond (Nat.blt id 355) (cond (Nat.blt id 354) ((id==353)&&(w==[1,0,3,3,3,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)) ((id==354)&&(w==[1,1,3,3,3,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4))) (cond (Nat.blt id 356) ((id==355)&&(w==[1,2,3,3,3,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)) ((id==356)&&(w==[1,3,3,3,3,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==4)))) (cond (Nat.blt id 359) (cond (Nat.blt id 358) ((id==357)&&(w==[1,1,4,3,3,3,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==358)&&(w==[1,4,3,3,3,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 360) ((id==359)&&(w==[4,3,3,3,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)) ((id==360)&&(w==[1,3,3,3,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==4))))) (cond (Nat.blt id 365) (cond (Nat.blt id 363) (cond (Nat.blt id 362) ((id==361)&&(w==[2,3,3,3,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==4)) ((id==362)&&(w==[3,3,3,3,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==4))) (cond (Nat.blt id 364) ((id==363)&&(w==[0,3,3,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==4)) ((id==364)&&(w==[3,3,3,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==4)))) (cond (Nat.blt id 367) (cond (Nat.blt id 366) ((id==365)&&(w==[0,1,1,0,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==366)&&(w==[1,1,0,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 368) ((id==367)&&(w==[0,1,2,0,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==368)&&(w==[1,2,0,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)))))) (cond (Nat.blt id 377) (cond (Nat.blt id 373) (cond (Nat.blt id 371) (cond (Nat.blt id 370) ((id==369)&&(w==[0,1,3,0,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==370)&&(w==[1,3,0,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 372) ((id==371)&&(w==[0,1,4,0,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==372)&&(w==[1,4,0,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)))) (cond (Nat.blt id 375) (cond (Nat.blt id 374) ((id==373)&&(w==[0,1,5,0,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==6)) ((id==374)&&(w==[1,5,0,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))) (cond (Nat.blt id 376) ((id==375)&&(w==[5,0,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)) ((id==376)&&(w==[1,0,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5))))) (cond (Nat.blt id 381) (cond (Nat.blt id 379) (cond (Nat.blt id 378) ((id==377)&&(w==[2,0,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)) ((id==378)&&(w==[1,0,2,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 380) ((id==379)&&(w==[0,1,1,2,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==380)&&(w==[1,1,2,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)))) (cond (Nat.blt id 383) (cond (Nat.blt id 382) ((id==381)&&(w==[0,1,2,2,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==382)&&(w==[1,2,2,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 384) ((id==383)&&(w==[1,2,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)) (cond (Nat.blt id 385) ((id==384)&&(w==[2,2,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)) ((id==385)&&(w==[0,2,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)))))))))) (cond (Nat.blt id 450) (cond (Nat.blt id 418) (cond (Nat.blt id 402) (cond (Nat.blt id 394) (cond (Nat.blt id 390) (cond (Nat.blt id 388) (cond (Nat.blt id 387) ((id==386)&&(w==[1,0,3,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==387)&&(w==[1,1,3,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 389) ((id==388)&&(w==[1,3,3,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==389)&&(w==[1,4,3,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)))) (cond (Nat.blt id 392) (cond (Nat.blt id 391) ((id==390)&&(w==[1,5,3,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==391)&&(w==[2,3,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5))) (cond (Nat.blt id 393) ((id==392)&&(w==[5,3,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)) ((id==393)&&(w==[1,3,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5))))) (cond (Nat.blt id 398) (cond (Nat.blt id 396) (cond (Nat.blt id 395) ((id==394)&&(w==[3,3,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)) ((id==395)&&(w==[5,4,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6))) (cond (Nat.blt id 397) ((id==396)&&(w==[1,4,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)) ((id==397)&&(w==[2,4,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)))) (cond (Nat.blt id 400) (cond (Nat.blt id 399) ((id==398)&&(w==[3,4,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)) ((id==399)&&(w==[1,0,5,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))) (cond (Nat.blt id 401) ((id==400)&&(w==[0,1,1,5,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==6)) ((id==401)&&(w==[1,1,5,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)))))) (cond (Nat.blt id 410) (cond (Nat.blt id 406) (cond (Nat.blt id 404) (cond (Nat.blt id 403) ((id==402)&&(w==[0,1,2,5,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==6)) ((id==403)&&(w==[1,2,5,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))) (cond (Nat.blt id 405) ((id==404)&&(w==[0,1,3,5,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==6)) ((id==405)&&(w==[1,3,5,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)))) (cond (Nat.blt id 408) (cond (Nat.blt id 407) ((id==406)&&(w==[0,1,4,5,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==6)) ((id==407)&&(w==[1,4,5,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))) (cond (Nat.blt id 409) ((id==408)&&(w==[0,1,6,5,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==7)) ((id==409)&&(w==[1,6,5,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==7))))) (cond (Nat.blt id 414) (cond (Nat.blt id 412) (cond (Nat.blt id 411) ((id==410)&&(w==[6,5,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==7)) ((id==411)&&(w==[1,5,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6))) (cond (Nat.blt id 413) ((id==412)&&(w==[2,5,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)) ((id==413)&&(w==[3,5,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)))) (cond (Nat.blt id 416) (cond (Nat.blt id 415) ((id==414)&&(w==[4,5,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)) ((id==415)&&(w==[5,5,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6))) (cond (Nat.blt id 417) ((id==416)&&(w==[2,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==5)) ((id==417)&&(w==[3,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==5))))))) (cond (Nat.blt id 434) (cond (Nat.blt id 426) (cond (Nat.blt id 422) (cond (Nat.blt id 420) (cond (Nat.blt id 419) ((id==418)&&(w==[4,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==5)) ((id==419)&&(w==[0,2,4,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==5))) (cond (Nat.blt id 421) ((id==420)&&(w==[1,1,0,2,3,4,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==5)) ((id==421)&&(w==[1,0,2,3,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)))) (cond (Nat.blt id 424) (cond (Nat.blt id 423) ((id==422)&&(w==[0,2,3,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)) ((id==423)&&(w==[1,0,3,3,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 425) ((id==424)&&(w==[0,3,3,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)) ((id==425)&&(w==[1,1,0,5,3,4,3,2,0,1,1,1,0,1,0,0])&&(n==16)&&(m==6))))) (cond (Nat.blt id 430) (cond (Nat.blt id 428) (cond (Nat.blt id 427) ((id==426)&&(w==[1,0,5,3,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==427)&&(w==[0,5,3,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6))) (cond (Nat.blt id 429) ((id==428)&&(w==[4,3,4,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==5)) ((id==429)&&(w==[5,3,4,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==6)))) (cond (Nat.blt id 432) (cond (Nat.blt id 431) ((id==430)&&(w==[0,3,4,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==5)) ((id==431)&&(w==[1,1,0,4,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5))) (cond (Nat.blt id 433) ((id==432)&&(w==[1,2,0,4,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==433)&&(w==[1,3,0,4,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)))))) (cond (Nat.blt id 442) (cond (Nat.blt id 438) (cond (Nat.blt id 436) (cond (Nat.blt id 435) ((id==434)&&(w==[1,4,0,4,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==435)&&(w==[1,5,0,4,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))) (cond (Nat.blt id 437) ((id==436)&&(w==[5,0,4,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)) ((id==437)&&(w==[1,0,4,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)))) (cond (Nat.blt id 440) (cond (Nat.blt id 439) ((id==438)&&(w==[2,0,4,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5)) ((id==439)&&(w==[3,0,4,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5))) (cond (Nat.blt id 441) ((id==440)&&(w==[1,1,4,4,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==5)) ((id==441)&&(w==[1,4,4,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==5))))) (cond (Nat.blt id 446) (cond (Nat.blt id 444) (cond (Nat.blt id 443) ((id==442)&&(w==[4,4,4,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==5)) ((id==443)&&(w==[1,1,0,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))) (cond (Nat.blt id 445) ((id==444)&&(w==[1,2,0,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==445)&&(w==[1,3,0,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)))) (cond (Nat.blt id 448) (cond (Nat.blt id 447) ((id==446)&&(w==[1,4,0,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==447)&&(w==[1,5,0,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))) (cond (Nat.blt id 449) ((id==448)&&(w==[1,6,0,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==7)) ((id==449)&&(w==[6,0,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==7)))))))) (cond (Nat.blt id 482) (cond (Nat.blt id 466) (cond (Nat.blt id 458) (cond (Nat.blt id 454) (cond (Nat.blt id 452) (cond (Nat.blt id 451) ((id==450)&&(w==[1,0,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)) ((id==451)&&(w==[2,0,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6))) (cond (Nat.blt id 453) ((id==452)&&(w==[3,0,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)) ((id==453)&&(w==[4,0,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)))) (cond (Nat.blt id 456) (cond (Nat.blt id 455) ((id==454)&&(w==[1,0,2,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==455)&&(w==[1,1,2,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))) (cond (Nat.blt id 457) ((id==456)&&(w==[1,3,2,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==457)&&(w==[1,4,2,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))))) (cond (Nat.blt id 462) (cond (Nat.blt id 460) (cond (Nat.blt id 459) ((id==458)&&(w==[1,5,2,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==459)&&(w==[1,6,2,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==7))) (cond (Nat.blt id 461) ((id==460)&&(w==[2,2,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)) ((id==461)&&(w==[6,2,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==7)))) (cond (Nat.blt id 464) (cond (Nat.blt id 463) ((id==462)&&(w==[1,2,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)) ((id==463)&&(w==[3,2,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6))) (cond (Nat.blt id 465) ((id==464)&&(w==[4,2,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)) ((id==465)&&(w==[5,2,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)))))) (cond (Nat.blt id 474) (cond (Nat.blt id 470) (cond (Nat.blt id 468) (cond (Nat.blt id 467) ((id==466)&&(w==[1,0,3,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==467)&&(w==[1,1,3,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))) (cond (Nat.blt id 469) ((id==468)&&(w==[1,2,3,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==469)&&(w==[1,3,3,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)))) (cond (Nat.blt id 472) (cond (Nat.blt id 471) ((id==470)&&(w==[1,4,3,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)) ((id==471)&&(w==[1,5,3,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6))) (cond (Nat.blt id 473) ((id==472)&&(w==[1,6,3,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==7)) ((id==473)&&(w==[6,3,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==7))))) (cond (Nat.blt id 478) (cond (Nat.blt id 476) (cond (Nat.blt id 475) ((id==474)&&(w==[1,3,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)) ((id==475)&&(w==[2,3,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6))) (cond (Nat.blt id 477) ((id==476)&&(w==[3,3,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)) ((id==477)&&(w==[4,3,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)))) (cond (Nat.blt id 480) (cond (Nat.blt id 479) ((id==478)&&(w==[5,3,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)) ((id==479)&&(w==[6,4,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==7))) (cond (Nat.blt id 481) ((id==480)&&(w==[1,4,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)) ((id==481)&&(w==[2,4,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6))))))) (cond (Nat.blt id 498) (cond (Nat.blt id 490) (cond (Nat.blt id 486) (cond (Nat.blt id 484) (cond (Nat.blt id 483) ((id==482)&&(w==[3,4,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)) ((id==483)&&(w==[4,4,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6))) (cond (Nat.blt id 485) ((id==484)&&(w==[5,4,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)) ((id==485)&&(w==[1,0,5,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==6)))) (cond (Nat.blt id 488) (cond (Nat.blt id 487) ((id==486)&&(w==[0,5,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==6)) ((id==487)&&(w==[1,0,6,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==7))) (cond (Nat.blt id 489) ((id==488)&&(w==[1,1,6,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==7)) ((id==489)&&(w==[1,2,6,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==7))))) (cond (Nat.blt id 494) (cond (Nat.blt id 492) (cond (Nat.blt id 491) ((id==490)&&(w==[1,3,6,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==7)) ((id==491)&&(w==[1,4,6,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==7))) (cond (Nat.blt id 493) ((id==492)&&(w==[1,5,6,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==7)) ((id==493)&&(w==[1,7,6,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==15)&&(m==8)))) (cond (Nat.blt id 496) (cond (Nat.blt id 495) ((id==494)&&(w==[7,6,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==8)) ((id==495)&&(w==[1,6,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==7))) (cond (Nat.blt id 497) ((id==496)&&(w==[2,6,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==7)) ((id==497)&&(w==[3,6,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==7)))))) (cond (Nat.blt id 506) (cond (Nat.blt id 502) (cond (Nat.blt id 500) (cond (Nat.blt id 499) ((id==498)&&(w==[4,6,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==7)) ((id==499)&&(w==[5,6,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==7))) (cond (Nat.blt id 501) ((id==500)&&(w==[0,6,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==14)&&(m==7)) ((id==501)&&(w==[0,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==6)))) (cond (Nat.blt id 504) (cond (Nat.blt id 503) ((id==502)&&(w==[2,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==6)) ((id==503)&&(w==[3,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==6))) (cond (Nat.blt id 505) ((id==504)&&(w==[6,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==7)) ((id==505)&&(w==[4,5,4,3,2,0,1,1,1,0,1,0,0])&&(n==13)&&(m==6))))) (cond (Nat.blt id 510) (cond (Nat.blt id 508) (cond (Nat.blt id 507) ((id==506)&&(w==[3,4,3,2,0,1,1,1,0,1,0,0])&&(n==12)&&(m==5)) ((id==507)&&(w==[4,4,3,2,0,1,1,1,0,1,0,0])&&(n==12)&&(m==5))) (cond (Nat.blt id 509) ((id==508)&&(w==[5,4,3,2,0,1,1,1,0,1,0,0])&&(n==12)&&(m==6)) ((id==509)&&(w==[2,3,2,0,1,1,1,0,1,0,0])&&(n==11)&&(m==4)))) (cond (Nat.blt id 512) (cond (Nat.blt id 511) ((id==510)&&(w==[4,3,2,0,1,1,1,0,1,0,0])&&(n==11)&&(m==5)) ((id==511)&&(w==[3,3,2,0,1,1,1,0,1,0,0])&&(n==11)&&(m==4))) (cond (Nat.blt id 513) ((id==512)&&(w==[2,2,0,1,1,1,0,1,0,0])&&(n==10)&&(m==3)) (cond (Nat.blt id 514) ((id==513)&&(w==[1,1,1,0,1,0,0])&&(n==7)&&(m==2)) ((id==514)&&(w==[0,1,0,0])&&(n==4)&&(m==2))))))))))))

private def okPrefix (bound id : ℕ) (w : List ℕ) (n m : ℕ) : Bool :=
  Nat.blt id bound && okRootSub id w n m

private def s0 : RefuteTree := rB [rT 2 12,rO 7 [(2,cE 8),(3,cE 9)],rO 4 [(2,c0 8 [(1,cE 11)])],rR 2 (c0 8 [(1,cE 11)]),rR 2 (c0 8 [(1,cE 11)]),rR 2 (c0 8 [(1,cE 11)])]
private theorem h0 : checkRefute (okPrefix 0) [4,0,2,1,3,2,0,1,1,0,1,0,0] 13 5 s0 = true := by decide
private def s1 : RefuteTree := rB [rT 2 12,rO 7 [(2,cE 8),(3,cE 9)],rO 4 [(2,c0 8 [(1,cE 11)])],rR 2 (c0 8 [(1,cE 11)]),rR 2 (c0 8 [(1,cE 11)])]
private theorem h1 : checkRefute (okPrefix 1) [2,0,2,1,3,2,0,1,1,0,1,0,0] 13 4 s1 = true := by decide
private def s2 : RefuteTree := rB [rT 1 12,rT 3 10,rS 1,rB [rT 2 12,rO 7 [(2,cE 8),(3,cE 9)],rO 4 [(2,c0 8 [(1,cE 11)])],rR 2 (c0 8 [(1,cE 11)]),rR 2 (c0 8 [(1,cE 11)])],rS 0]
private theorem h2 : checkRefute (okPrefix 2) [0,2,1,3,2,0,1,1,0,1,0,0] 12 4 s2 = true := by decide
private def s3 : RefuteTree := rB [rB [rT 4 12,rT 6 10,rO 2 [(3,cE 9)],rR 2 (cE 8),rR 2 (cE 8),rR 2 (cE 8)],rT 5 10,rO 1 [(2,cE 8)],rO 1 [(2,cE 8)],rO 1 [(2,cE 8)],rO 1 [(2,cE 8)]]
private theorem h3 : checkRefute (okPrefix 3) [4,3,0,3,1,3,2,0,1,1,0,1,0,0] 14 5 s3 = true := by decide
private def s4 : RefuteTree := rB [rB [rT 4 12,rT 6 10,rO 2 [(3,cE 9)],rR 2 (cE 8),rR 2 (cE 8)],rT 5 10,rO 1 [(2,cE 8)],rO 1 [(2,cE 8)],rO 1 [(2,cE 8)]]
private theorem h4 : checkRefute (okPrefix 4) [1,3,0,3,1,3,2,0,1,1,0,1,0,0] 14 4 s4 = true := by decide
private def s5 : RefuteTree := rB [rT 2 12,rS 4,rB [rB [rT 4 12,rT 6 10,rO 2 [(3,cE 9)],rR 2 (cE 8),rR 2 (cE 8)],rT 5 10,rO 1 [(2,cE 8)],rO 1 [(2,cE 8)],rO 1 [(2,cE 8)]],rB [rB [rT 4 12,rT 6 10,rO 2 [(3,cE 9)],rR 2 (cE 8),rR 2 (cE 8)],rT 5 10,rO 1 [(2,cE 8)],rO 1 [(2,cE 8)],rO 1 [(2,cE 8)]],rS 3]
private theorem h5 : checkRefute (okPrefix 5) [3,0,3,1,3,2,0,1,1,0,1,0,0] 13 4 s5 = true := by decide
private def s6 : RefuteTree := rB [rT 2 12,rO 7 [(2,cE 8),(3,cE 9)],rO 7 [(2,cE 8),(3,cE 9)],rO 7 [(2,cE 8),(3,cE 9)],rO 7 [(2,cE 8),(3,cE 9)],rO 7 [(2,cE 8),(3,cE 9)],rO 7 [(2,cE 8),(3,cE 9)]]
private theorem h6 : checkRefute (okPrefix 6) [5,0,4,1,3,2,0,1,1,0,1,0,0] 13 6 s6 = true := by decide
private def s7 : RefuteTree := rB [rT 2 12,rO 7 [(2,cE 8),(3,cE 9)],rO 7 [(2,cE 8),(3,cE 9)],rO 7 [(2,cE 8),(3,cE 9)],rO 7 [(2,cE 8),(3,cE 9)],rO 7 [(2,cE 8),(3,cE 9)]]
private theorem h7 : checkRefute (okPrefix 7) [2,0,4,1,3,2,0,1,1,0,1,0,0] 13 5 s7 = true := by decide
private def s8 : RefuteTree := rB [rT 2 12,rO 7 [(2,cE 8),(3,cE 9)],rO 7 [(2,cE 8),(3,cE 9)],rO 7 [(2,cE 8),(3,cE 9)],rO 7 [(2,cE 8),(3,cE 9)],rO 7 [(2,cE 8),(3,cE 9)]]
private theorem h8 : checkRefute (okPrefix 8) [3,0,4,1,3,2,0,1,1,0,1,0,0] 13 5 s8 = true := by decide
private def s9 : RefuteTree := rB [rT 2 12,rO 7 [(2,cE 8),(3,cE 9)],rO 7 [(2,cE 8),(3,cE 9)],rO 7 [(2,cE 8),(3,cE 9)],rO 7 [(2,cE 8),(3,cE 9)],rO 7 [(2,cE 8),(3,cE 9)]]
private theorem h9 : checkRefute (okPrefix 9) [4,0,4,1,3,2,0,1,1,0,1,0,0] 13 5 s9 = true := by decide
private def s10 : RefuteTree := rB [rB [rT 1 12,rT 3 10,rR 3 (c0 9 [(0,cE 11)]),rS 5,rR 3 (c0 9 [(0,cE 11)])],rO 4 [(2,cE 8)],rO 4 [(2,cE 8)],rO 4 [(2,cE 8)],rO 4 [(2,cE 8)]]
private theorem h10 : checkRefute (okPrefix 10) [3,1,3,2,0,1,1,0,1,0,0] 11 4 s10 = true := by decide
private def s11 : RefuteTree := rB [rT 4 7,rT 5 6,rB [rS 2,rO 4 [(2,cE 8)],rO 4 [(2,cE 8)],rO 4 [(2,cE 8)],rO 4 [(2,cE 8)]],rS 10,rB [rB [rT 1 12,rT 3 10,rS 7,rS 8,rS 9,rS 6],rO 4 [(2,cE 8)],rO 4 [(2,cE 8)],rO 4 [(2,cE 8)],rO 4 [(2,cE 8)],rO 4 [(2,cE 8)]]]
private theorem h11 : checkRefute (okPrefix 11) [1,3,2,0,1,1,0,1,0,0] 10 4 s11 = true := by decide
private def s12 : RefuteTree := rB [rT 2 14,rB [rB [rT 4 14,rT 3 15,rO 2 [(2,cE 10)],rR 2 (cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])],rB [rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 0 (c0 1 [(2,c0 11 [(1,cE 14)])]),rR 0 (c0 1 [(2,c0 11 [(1,cE 14)])])],rO 2 [(2,c0 10 [(1,cE 13)])]]
private theorem h12 : checkRefute (okPrefix 12) [1,0,2,2,0,2,2,0,1,1,1,0,1,0,0] 15 3 s12 = true := by decide
private def s13 : RefuteTree := rB [rI 10 [(0,cE 12),(1,cE 13)],rB [rB [rT 1 17,rT 3 15,rO 2 [(2,cE 10)],rR 2 (cE 9)],rT 3 14,rR 1 (c0 3 [(2,c0 15 [(0,cE 16)])]),rR 1 (c0 3 [(2,c0 15 [(0,cE 16)])])],rB [rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rT 3 14,rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])],rI 10 [(0,cE 12),(1,cE 13)]]
private theorem h13 : checkRefute (okPrefix 13) [1,1,2,2,0,2,2,0,1,1,1,0,1,0,0] 15 3 s13 = true := by decide
private def s14 : RefuteTree := rB [rO 2 [(2,c0 10 [(1,cE 13)])],rB [rB [rT 1 17,rT 3 15,rO 2 [(2,cE 10)],rR 2 (cE 9),rR 2 (cE 9)],rR 1 (c0 3 [(2,c0 15 [(0,cE 16)])]),rR 1 (c0 3 [(2,c0 15 [(0,cE 16)])]),rR 1 (c0 3 [(2,c0 15 [(0,cE 16)])]),rR 1 (c0 3 [(2,c0 15 [(0,cE 16)])])],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])]]
private theorem h14 : checkRefute (okPrefix 14) [1,3,2,2,0,2,2,0,1,1,1,0,1,0,0] 15 4 s14 = true := by decide
private def s15 : RefuteTree := rB [rT 4 11,rS 12,rB [rT 2 14,rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])],rB [rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 0 (c0 1 [(2,c0 11 [(1,cE 14)])]),rR 0 (c0 1 [(2,c0 11 [(1,cE 14)])])],rO 2 [(2,c0 10 [(1,cE 13)])]],rR 2 (c0 9 [(1,cE 12)])]
private theorem h15 : checkRefute (okPrefix 15) [0,2,2,0,2,2,0,1,1,1,0,1,0,0] 14 3 s15 = true := by decide
private def s16 : RefuteTree := rB [rT 4 11,rB [rO 2 [(2,c0 10 [(1,cE 13)])],rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rO 2 [(2,c0 10 [(1,cE 13)])],rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])])],rO 1 [(2,c0 9 [(1,cE 12)])],rR 2 (c0 9 [(1,cE 12)])]
private theorem h16 : checkRefute (okPrefix 16) [2,2,2,0,2,2,0,1,1,1,0,1,0,0] 14 3 s16 = true := by decide
private def s17 : RefuteTree := rB [rO 7 [(2,c1 10 [(0,cE 12)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h17 : checkRefute (okPrefix 17) [4,1,0,3,2,0,2,2,0,1,1,1,0,1,0,0] 16 5 s17 = true := by decide
private def s18 : RefuteTree := rB [rO 7 [(2,c1 10 [(0,cE 12)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h18 : checkRefute (okPrefix 18) [1,1,0,3,2,0,2,2,0,1,1,1,0,1,0,0] 16 4 s18 = true := by decide
private def s19 : RefuteTree := rB [rO 7 [(2,c1 10 [(0,cE 12)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h19 : checkRefute (okPrefix 19) [2,1,0,3,2,0,2,2,0,1,1,1,0,1,0,0] 16 4 s19 = true := by decide
private def s20 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h20 : checkRefute (okPrefix 20) [4,2,0,3,2,0,2,2,0,1,1,1,0,1,0,0] 16 5 s20 = true := by decide
private def s21 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h21 : checkRefute (okPrefix 21) [1,2,0,3,2,0,2,2,0,1,1,1,0,1,0,0] 16 4 s21 = true := by decide
private def s22 : RefuteTree := rB [rT 2 14,rS 21,rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]],rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]],rS 20]
private theorem h22 : checkRefute (okPrefix 22) [2,0,3,2,0,2,2,0,1,1,1,0,1,0,0] 15 4 s22 = true := by decide
private def s23 : RefuteTree := rB [rT 2 16,rT 3 15,rB [rT 8 11,rT 5 14,rT 9 10,rO 7 [(2,c1 10 [(0,cE 12)]),(3,cE 13)],rO 7 [(2,c1 10 [(0,cE 12)]),(3,cE 13)]],rR 2 (cE 9),rR 2 (cE 9)]
private theorem h23 : checkRefute (okPrefix 23) [2,0,1,1,3,2,0,2,2,0,1,1,1,0,1,0,0] 17 4 s23 = true := by decide
private def s24 : RefuteTree := rB [rB [rT 1 17,rT 3 15,rO 2 [(2,cE 10)],rR 2 (cE 9),rR 2 (cE 9),rR 2 (cE 9)],rT 3 14,rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h24 : checkRefute (okPrefix 24) [4,1,1,3,2,0,2,2,0,1,1,1,0,1,0,0] 16 5 s24 = true := by decide
private def s25 : RefuteTree := rB [rB [rT 1 17,rT 3 15,rO 2 [(2,cE 10)],rR 2 (cE 9),rR 2 (cE 9)],rT 3 14,rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h25 : checkRefute (okPrefix 25) [1,1,1,3,2,0,2,2,0,1,1,1,0,1,0,0] 16 4 s25 = true := by decide
private def s26 : RefuteTree := rB [rB [rT 1 17,rT 3 15,rO 2 [(2,cE 10)],rR 2 (cE 9),rR 2 (cE 9)],rT 3 14,rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h26 : checkRefute (okPrefix 26) [2,1,1,3,2,0,2,2,0,1,1,1,0,1,0,0] 16 4 s26 = true := by decide
private def s27 : RefuteTree := rB [rB [rT 1 16,rT 3 14,rS 23,rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]],rS 25,rS 26,rB [rB [rT 1 17,rT 3 15,rO 2 [(2,cE 10)],rR 2 (cE 9),rR 2 (cE 9)],rT 3 14,rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]],rS 24]
private theorem h27 : checkRefute (okPrefix 27) [1,1,3,2,0,2,2,0,1,1,1,0,1,0,0] 15 4 s27 = true := by decide
private def s28 : RefuteTree := rB [rT 1 16,rO 1 [(2,cE 9)],rB [rT 2 16,rT 3 15,rB [rT 8 11,rB [rT 4 16,rT 5 15,rO 6 [(0,cE 11),(3,cE 13)],rR 2 (c0 9 [(0,cE 10)]),rR 2 (c0 9 [(0,cE 10)])],rT 9 10,rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])])],rR 2 (cE 9),rR 2 (cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h28 : checkRefute (okPrefix 28) [0,1,2,3,2,0,2,2,0,1,1,1,0,1,0,0] 16 4 s28 = true := by decide
private def s29 : RefuteTree := rB [rS 28,rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rB [rB [rT 1 17,rT 3 15,rO 2 [(2,cE 10)],rR 2 (cE 9),rR 2 (cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]],rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])])]
private theorem h29 : checkRefute (okPrefix 29) [1,2,3,2,0,2,2,0,1,1,1,0,1,0,0] 15 4 s29 = true := by decide
private def s30 : RefuteTree := rB [rT 4 11,rB [rT 2 14,rS 18,rS 19,rB [rO 7 [(2,c1 10 [(0,cE 12)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]],rS 17],rS 22,rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h30 : checkRefute (okPrefix 30) [0,3,2,0,2,2,0,1,1,1,0,1,0,0] 14 4 s30 = true := by decide
private def s31 : RefuteTree := rB [rT 4 11,rS 27,rO 5 [(2,c1 10 [(0,cE 12)])],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h31 : checkRefute (okPrefix 31) [1,3,2,0,2,2,0,1,1,1,0,1,0,0] 14 4 s31 = true := by decide
private def s32 : RefuteTree := rB [rS 30,rS 31,rB [rT 4 11,rS 29,rO 1 [(2,c0 9 [(1,cE 12)])],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])],rO 7 [(2,c1 10 [(0,cE 12)])],rO 7 [(2,c1 10 [(0,cE 12)])]]
private theorem h32 : checkRefute (okPrefix 32) [3,2,0,2,2,0,1,1,1,0,1,0,0] 13 4 s32 = true := by decide
private def s33 : RefuteTree := rB [rT 2 14,rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])],rO 6 [(0,cE 11),(2,cE 9)],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])]]
private theorem h33 : checkRefute (okPrefix 33) [4,0,2,3,0,2,2,0,1,1,1,0,1,0,0] 15 5 s33 = true := by decide
private def s34 : RefuteTree := rB [rT 2 14,rB [rB [rT 4 14,rT 3 15,rO 2 [(2,cE 10)],rR 2 (cE 9),rR 2 (cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])],rO 6 [(0,cE 11),(2,cE 9)],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])]]
private theorem h34 : checkRefute (okPrefix 34) [1,0,2,3,0,2,2,0,1,1,1,0,1,0,0] 15 4 s34 = true := by decide
private def s35 : RefuteTree := rB [rT 2 14,rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])],rO 6 [(0,cE 11),(2,cE 9)],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])]]
private theorem h35 : checkRefute (okPrefix 35) [2,0,2,3,0,2,2,0,1,1,1,0,1,0,0] 15 4 s35 = true := by decide
private def s36 : RefuteTree := rB [rB [rT 1 17,rT 3 15,rO 2 [(2,cE 10)],rR 2 (cE 9),rR 2 (cE 9)],rT 3 14,rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])]
private theorem h36 : checkRefute (okPrefix 36) [1,1,1,2,3,0,2,2,0,1,1,1,0,1,0,0] 16 4 s36 = true := by decide
private def s37 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rT 3 14,rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])]
private theorem h37 : checkRefute (okPrefix 37) [1,2,1,2,3,0,2,2,0,1,1,1,0,1,0,0] 16 4 s37 = true := by decide
private def s38 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rT 3 14,rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])]
private theorem h38 : checkRefute (okPrefix 38) [1,3,1,2,3,0,2,2,0,1,1,1,0,1,0,0] 16 4 s38 = true := by decide
private def s39 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rT 3 14,rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])]
private theorem h39 : checkRefute (okPrefix 39) [1,4,1,2,3,0,2,2,0,1,1,1,0,1,0,0] 16 5 s39 = true := by decide
private def s40 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rS 39,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h40 : checkRefute (okPrefix 40) [4,1,2,3,0,2,2,0,1,1,1,0,1,0,0] 15 5 s40 = true := by decide
private def s41 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rS 36,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h41 : checkRefute (okPrefix 41) [1,1,2,3,0,2,2,0,1,1,1,0,1,0,0] 15 4 s41 = true := by decide
private def s42 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rS 37,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h42 : checkRefute (okPrefix 42) [2,1,2,3,0,2,2,0,1,1,1,0,1,0,0] 15 4 s42 = true := by decide
private def s43 : RefuteTree := rB [rO 2 [(2,c0 10 [(1,cE 13)])],rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])]]
private theorem h43 : checkRefute (okPrefix 43) [4,2,2,3,0,2,2,0,1,1,1,0,1,0,0] 15 5 s43 = true := by decide
private def s44 : RefuteTree := rB [rO 2 [(2,c0 10 [(1,cE 13)])],rB [rB [rT 1 17,rT 3 15,rO 2 [(2,cE 10)],rR 2 (cE 9),rR 2 (cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])]]
private theorem h44 : checkRefute (okPrefix 44) [1,2,2,3,0,2,2,0,1,1,1,0,1,0,0] 15 4 s44 = true := by decide
private def s45 : RefuteTree := rB [rO 2 [(2,c0 10 [(1,cE 13)])],rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])]]
private theorem h45 : checkRefute (okPrefix 45) [3,2,2,3,0,2,2,0,1,1,1,0,1,0,0] 15 4 s45 = true := by decide
private def s46 : RefuteTree := rB [rO 2 [(2,c0 10 [(1,cE 13)])],rR 3 (c0 12 [(0,cE 14)]),rR 3 (c0 12 [(0,cE 14)]),rO 2 [(2,c0 10 [(1,cE 13)])],rR 3 (c0 12 [(0,cE 14)]),rR 3 (c0 12 [(0,cE 14)])]
private theorem h46 : checkRefute (okPrefix 46) [4,3,2,3,0,2,2,0,1,1,1,0,1,0,0] 15 5 s46 = true := by decide
private def s47 : RefuteTree := rB [rO 2 [(2,c0 10 [(1,cE 13)])],rR 3 (c0 12 [(0,cE 14)]),rR 3 (c0 12 [(0,cE 14)]),rO 2 [(2,c0 10 [(1,cE 13)])],rR 3 (c0 12 [(0,cE 14)])]
private theorem h47 : checkRefute (okPrefix 47) [1,3,2,3,0,2,2,0,1,1,1,0,1,0,0] 15 4 s47 = true := by decide
private def s48 : RefuteTree := rB [rB [rT 1 17,rT 3 15,rO 2 [(2,cE 10)],rR 2 (cE 9),rR 2 (cE 9),rR 2 (cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])]
private theorem h48 : checkRefute (okPrefix 48) [1,1,4,2,3,0,2,2,0,1,1,1,0,1,0,0] 16 5 s48 = true := by decide
private def s49 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])]
private theorem h49 : checkRefute (okPrefix 49) [1,5,4,2,3,0,2,2,0,1,1,1,0,1,0,0] 16 6 s49 = true := by decide
private def s50 : RefuteTree := rB [rO 2 [(2,c0 10 [(1,cE 13)])],rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])]]
private theorem h50 : checkRefute (okPrefix 50) [2,4,2,3,0,2,2,0,1,1,1,0,1,0,0] 15 5 s50 = true := by decide
private def s51 : RefuteTree := rB [rO 2 [(2,c0 10 [(1,cE 13)])],rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])]]
private theorem h51 : checkRefute (okPrefix 51) [3,4,2,3,0,2,2,0,1,1,1,0,1,0,0] 15 5 s51 = true := by decide
private def s52 : RefuteTree := rB [rO 2 [(2,c0 10 [(1,cE 13)])],rS 49,rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])]]
private theorem h52 : checkRefute (okPrefix 52) [5,4,2,3,0,2,2,0,1,1,1,0,1,0,0] 15 6 s52 = true := by decide
private def s53 : RefuteTree := rB [rT 4 11,rB [rO 2 [(2,c0 10 [(1,cE 13)])],rS 48,rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])]],rS 50,rS 51,rB [rO 2 [(2,c0 10 [(1,cE 13)])],rR 4 (c0 14 [(0,cE 15)]),rR 4 (c0 14 [(0,cE 15)]),rR 4 (c0 14 [(0,cE 15)]),rO 2 [(2,c0 10 [(1,cE 13)])],rR 4 (c0 14 [(0,cE 15)])],rS 52]
private theorem h53 : checkRefute (okPrefix 53) [4,2,3,0,2,2,0,1,1,1,0,1,0,0] 14 5 s53 = true := by decide
private def s54 : RefuteTree := rB [rT 4 11,rS 34,rS 35,rB [rT 2 14,rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])],rO 6 [(0,cE 11),(2,cE 9)],rO 2 [(2,c0 10 [(1,cE 13)])],rO 2 [(2,c0 10 [(1,cE 13)])]],rS 33]
private theorem h54 : checkRefute (okPrefix 54) [0,2,3,0,2,2,0,1,1,1,0,1,0,0] 14 4 s54 = true := by decide
private def s55 : RefuteTree := rB [rT 4 11,rS 41,rS 42,rB [rO 6 [(0,cE 11),(2,cE 9)],rS 38,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]],rS 40]
private theorem h55 : checkRefute (okPrefix 55) [1,2,3,0,2,2,0,1,1,1,0,1,0,0] 14 4 s55 = true := by decide
private def s56 : RefuteTree := rB [rT 4 11,rS 47,rB [rO 2 [(2,c0 10 [(1,cE 13)])],rR 3 (c0 12 [(0,cE 14)]),rR 3 (c0 12 [(0,cE 14)]),rO 2 [(2,c0 10 [(1,cE 13)])],rR 3 (c0 12 [(0,cE 14)])],rB [rO 2 [(2,c0 10 [(1,cE 13)])],rR 3 (c0 12 [(0,cE 14)]),rR 3 (c0 12 [(0,cE 14)]),rO 2 [(2,c0 10 [(1,cE 13)])],rR 3 (c0 12 [(0,cE 14)])],rS 46]
private theorem h56 : checkRefute (okPrefix 56) [3,2,3,0,2,2,0,1,1,1,0,1,0,0] 14 4 s56 = true := by decide
private def s57 : RefuteTree := rB [rO 7 [(2,cE 10),(3,cE 12)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h57 : checkRefute (okPrefix 57) [1,1,0,3,3,0,2,2,0,1,1,1,0,1,0,0] 16 4 s57 = true := by decide
private def s58 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h58 : checkRefute (okPrefix 58) [1,2,0,3,3,0,2,2,0,1,1,1,0,1,0,0] 16 4 s58 = true := by decide
private def s59 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h59 : checkRefute (okPrefix 59) [1,3,0,3,3,0,2,2,0,1,1,1,0,1,0,0] 16 4 s59 = true := by decide
private def s60 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h60 : checkRefute (okPrefix 60) [1,4,0,3,3,0,2,2,0,1,1,1,0,1,0,0] 16 5 s60 = true := by decide
private def s61 : RefuteTree := rB [rT 2 14,rS 60,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h61 : checkRefute (okPrefix 61) [4,0,3,3,0,2,2,0,1,1,1,0,1,0,0] 15 5 s61 = true := by decide
private def s62 : RefuteTree := rB [rT 2 14,rS 57,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h62 : checkRefute (okPrefix 62) [1,0,3,3,0,2,2,0,1,1,1,0,1,0,0] 15 4 s62 = true := by decide
private def s63 : RefuteTree := rB [rT 2 14,rS 58,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h63 : checkRefute (okPrefix 63) [2,0,3,3,0,2,2,0,1,1,1,0,1,0,0] 15 4 s63 = true := by decide
private def s64 : RefuteTree := rB [rT 4 11,rS 62,rS 63,rB [rT 2 14,rS 59,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]],rS 61]
private theorem h64 : checkRefute (okPrefix 64) [0,3,3,0,2,2,0,1,1,1,0,1,0,0] 14 4 s64 = true := by decide
private def s65 : RefuteTree := rB [rO 7 [(2,cE 10),(3,cE 12)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h65 : checkRefute (okPrefix 65) [1,1,0,4,3,0,2,2,0,1,1,1,0,1,0,0] 16 5 s65 = true := by decide
private def s66 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h66 : checkRefute (okPrefix 66) [1,2,0,4,3,0,2,2,0,1,1,1,0,1,0,0] 16 5 s66 = true := by decide
private def s67 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h67 : checkRefute (okPrefix 67) [1,3,0,4,3,0,2,2,0,1,1,1,0,1,0,0] 16 5 s67 = true := by decide
private def s68 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rR 4 (c0 13 [(0,cE 15)]),rR 4 (c0 13 [(0,cE 15)]),rR 4 (c0 13 [(0,cE 15)]),rO 1 [(2,cE 9)],rR 4 (c0 13 [(0,cE 15)])]
private theorem h68 : checkRefute (okPrefix 68) [1,4,0,4,3,0,2,2,0,1,1,1,0,1,0,0] 16 5 s68 = true := by decide
private def s69 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h69 : checkRefute (okPrefix 69) [1,5,0,4,3,0,2,2,0,1,1,1,0,1,0,0] 16 6 s69 = true := by decide
private def s70 : RefuteTree := rB [rT 2 14,rS 69,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h70 : checkRefute (okPrefix 70) [5,0,4,3,0,2,2,0,1,1,1,0,1,0,0] 15 6 s70 = true := by decide
private def s71 : RefuteTree := rB [rT 2 14,rS 65,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h71 : checkRefute (okPrefix 71) [1,0,4,3,0,2,2,0,1,1,1,0,1,0,0] 15 5 s71 = true := by decide
private def s72 : RefuteTree := rB [rT 2 14,rS 66,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h72 : checkRefute (okPrefix 72) [2,0,4,3,0,2,2,0,1,1,1,0,1,0,0] 15 5 s72 = true := by decide
private def s73 : RefuteTree := rB [rT 2 14,rS 67,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h73 : checkRefute (okPrefix 73) [3,0,4,3,0,2,2,0,1,1,1,0,1,0,0] 15 5 s73 = true := by decide
private def s74 : RefuteTree := rB [rB [rT 1 17,rT 3 15,rO 2 [(2,cE 10)],rR 2 (cE 9),rR 2 (cE 9),rR 2 (cE 9)],rT 3 14,rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h74 : checkRefute (okPrefix 74) [1,1,1,4,3,0,2,2,0,1,1,1,0,1,0,0] 16 5 s74 = true := by decide
private def s75 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rT 3 14,rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h75 : checkRefute (okPrefix 75) [1,2,1,4,3,0,2,2,0,1,1,1,0,1,0,0] 16 5 s75 = true := by decide
private def s76 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rT 3 14,rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h76 : checkRefute (okPrefix 76) [1,3,1,4,3,0,2,2,0,1,1,1,0,1,0,0] 16 5 s76 = true := by decide
private def s77 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rT 3 14,rR 4 (c0 13 [(0,cE 15)]),rR 4 (c0 13 [(0,cE 15)]),rO 1 [(2,cE 9)],rR 4 (c0 13 [(0,cE 15)])]
private theorem h77 : checkRefute (okPrefix 77) [1,4,1,4,3,0,2,2,0,1,1,1,0,1,0,0] 16 5 s77 = true := by decide
private def s78 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rT 3 14,rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h78 : checkRefute (okPrefix 78) [1,5,1,4,3,0,2,2,0,1,1,1,0,1,0,0] 16 6 s78 = true := by decide
private def s79 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rS 78,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h79 : checkRefute (okPrefix 79) [5,1,4,3,0,2,2,0,1,1,1,0,1,0,0] 15 6 s79 = true := by decide
private def s80 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rS 74,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h80 : checkRefute (okPrefix 80) [1,1,4,3,0,2,2,0,1,1,1,0,1,0,0] 15 5 s80 = true := by decide
private def s81 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rS 75,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h81 : checkRefute (okPrefix 81) [2,1,4,3,0,2,2,0,1,1,1,0,1,0,0] 15 5 s81 = true := by decide
private def s82 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rS 76,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h82 : checkRefute (okPrefix 82) [3,1,4,3,0,2,2,0,1,1,1,0,1,0,0] 15 5 s82 = true := by decide
private def s83 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rS 77,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h83 : checkRefute (okPrefix 83) [4,1,4,3,0,2,2,0,1,1,1,0,1,0,0] 15 5 s83 = true := by decide
private def s84 : RefuteTree := rB [rO 7 [(2,cE 10),(3,cE 12)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h84 : checkRefute (okPrefix 84) [1,1,2,4,3,0,2,2,0,1,1,1,0,1,0,0] 16 5 s84 = true := by decide
private def s85 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h85 : checkRefute (okPrefix 85) [1,3,2,4,3,0,2,2,0,1,1,1,0,1,0,0] 16 5 s85 = true := by decide
private def s86 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rR 4 (c0 13 [(0,cE 15)]),rR 4 (c0 13 [(0,cE 15)]),rR 4 (c0 13 [(0,cE 15)]),rO 1 [(2,cE 9)],rR 4 (c0 13 [(0,cE 15)])]
private theorem h86 : checkRefute (okPrefix 86) [1,4,2,4,3,0,2,2,0,1,1,1,0,1,0,0] 16 5 s86 = true := by decide
private def s87 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h87 : checkRefute (okPrefix 87) [1,5,2,4,3,0,2,2,0,1,1,1,0,1,0,0] 16 6 s87 = true := by decide
private def s88 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rS 87,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h88 : checkRefute (okPrefix 88) [5,2,4,3,0,2,2,0,1,1,1,0,1,0,0] 15 6 s88 = true := by decide
private def s89 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rS 84,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h89 : checkRefute (okPrefix 89) [1,2,4,3,0,2,2,0,1,1,1,0,1,0,0] 15 5 s89 = true := by decide
private def s90 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rS 85,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h90 : checkRefute (okPrefix 90) [3,2,4,3,0,2,2,0,1,1,1,0,1,0,0] 15 5 s90 = true := by decide
private def s91 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rS 86,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h91 : checkRefute (okPrefix 91) [4,2,4,3,0,2,2,0,1,1,1,0,1,0,0] 15 5 s91 = true := by decide
private def s92 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 12 [(0,cE 14)]),rR 3 (c0 12 [(0,cE 14)]),rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 12 [(0,cE 14)]),rR 3 (c0 12 [(0,cE 14)]),rR 3 (c0 12 [(0,cE 14)])]
private theorem h92 : checkRefute (okPrefix 92) [5,3,4,3,0,2,2,0,1,1,1,0,1,0,0] 15 6 s92 = true := by decide
private def s93 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 12 [(0,cE 14)]),rR 3 (c0 12 [(0,cE 14)]),rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 12 [(0,cE 14)]),rR 3 (c0 12 [(0,cE 14)])]
private theorem h93 : checkRefute (okPrefix 93) [1,3,4,3,0,2,2,0,1,1,1,0,1,0,0] 15 5 s93 = true := by decide
private def s94 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 12 [(0,cE 14)]),rR 3 (c0 12 [(0,cE 14)]),rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 12 [(0,cE 14)]),rR 3 (c0 12 [(0,cE 14)])]
private theorem h94 : checkRefute (okPrefix 94) [2,3,4,3,0,2,2,0,1,1,1,0,1,0,0] 15 5 s94 = true := by decide
private def s95 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 12 [(0,cE 14)]),rR 3 (c0 12 [(0,cE 14)]),rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 12 [(0,cE 14)]),rR 3 (c0 12 [(0,cE 14)])]
private theorem h95 : checkRefute (okPrefix 95) [3,3,4,3,0,2,2,0,1,1,1,0,1,0,0] 15 5 s95 = true := by decide
private def s96 : RefuteTree := rB [rO 7 [(2,cE 10),(3,cE 12)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h96 : checkRefute (okPrefix 96) [1,1,5,4,3,0,2,2,0,1,1,1,0,1,0,0] 16 6 s96 = true := by decide
private def s97 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h97 : checkRefute (okPrefix 97) [1,2,5,4,3,0,2,2,0,1,1,1,0,1,0,0] 16 6 s97 = true := by decide
private def s98 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h98 : checkRefute (okPrefix 98) [1,3,5,4,3,0,2,2,0,1,1,1,0,1,0,0] 16 6 s98 = true := by decide
private def s99 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rR 4 (c0 13 [(0,cE 15)]),rR 4 (c0 13 [(0,cE 15)]),rR 4 (c0 13 [(0,cE 15)]),rO 1 [(2,cE 9)],rR 4 (c0 13 [(0,cE 15)]),rR 4 (c0 13 [(0,cE 15)])]
private theorem h99 : checkRefute (okPrefix 99) [1,4,5,4,3,0,2,2,0,1,1,1,0,1,0,0] 16 6 s99 = true := by decide
private def s100 : RefuteTree := rB [rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h100 : checkRefute (okPrefix 100) [1,6,5,4,3,0,2,2,0,1,1,1,0,1,0,0] 16 7 s100 = true := by decide
private def s101 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rS 100,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h101 : checkRefute (okPrefix 101) [6,5,4,3,0,2,2,0,1,1,1,0,1,0,0] 15 7 s101 = true := by decide
private def s102 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rS 96,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h102 : checkRefute (okPrefix 102) [1,5,4,3,0,2,2,0,1,1,1,0,1,0,0] 15 6 s102 = true := by decide
private def s103 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rS 97,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h103 : checkRefute (okPrefix 103) [2,5,4,3,0,2,2,0,1,1,1,0,1,0,0] 15 6 s103 = true := by decide
private def s104 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rS 98,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h104 : checkRefute (okPrefix 104) [3,5,4,3,0,2,2,0,1,1,1,0,1,0,0] 15 6 s104 = true := by decide
private def s105 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rS 99,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h105 : checkRefute (okPrefix 105) [4,5,4,3,0,2,2,0,1,1,1,0,1,0,0] 15 6 s105 = true := by decide
private def s106 : RefuteTree := rB [rT 4 11,rS 71,rS 72,rS 73,rB [rT 2 14,rS 68,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]],rS 70]
private theorem h106 : checkRefute (okPrefix 106) [0,4,3,0,2,2,0,1,1,1,0,1,0,0] 14 5 s106 = true := by decide
private def s107 : RefuteTree := rB [rT 4 11,rS 102,rS 103,rS 104,rS 105,rB [rO 6 [(0,cE 11),(2,cE 9)],rR 5 (c0 14 [(0,cE 15)]),rR 5 (c0 14 [(0,cE 15)]),rR 5 (c0 14 [(0,cE 15)]),rR 5 (c0 14 [(0,cE 15)]),rO 6 [(0,cE 11),(2,cE 9)],rR 5 (c0 14 [(0,cE 15)])],rS 101]
private theorem h107 : checkRefute (okPrefix 107) [5,4,3,0,2,2,0,1,1,1,0,1,0,0] 14 6 s107 = true := by decide
private def s108 : RefuteTree := rB [rT 4 11,rS 89,rB [rO 6 [(0,cE 11),(2,cE 9)],rR 2 (c0 9 [(1,c0 14 [(0,cE 15)])]),rO 6 [(0,cE 11),(2,cE 9)],rR 2 (c0 9 [(1,c0 14 [(0,cE 15)])]),rR 2 (c0 9 [(1,c0 14 [(0,cE 15)])]),rR 2 (c0 9 [(1,c0 14 [(0,cE 15)])])],rS 90,rS 91,rS 88]
private theorem h108 : checkRefute (okPrefix 108) [2,4,3,0,2,2,0,1,1,1,0,1,0,0] 14 5 s108 = true := by decide
private def s109 : RefuteTree := rB [rT 4 11,rS 93,rS 94,rS 95,rB [rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 12 [(0,cE 14)]),rR 3 (c0 12 [(0,cE 14)]),rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 12 [(0,cE 14)]),rR 3 (c0 12 [(0,cE 14)])],rS 92]
private theorem h109 : checkRefute (okPrefix 109) [3,4,3,0,2,2,0,1,1,1,0,1,0,0] 14 5 s109 = true := by decide
private def s110 : RefuteTree := rB [rS 106,rB [rT 4 11,rS 80,rS 81,rS 82,rS 83,rS 79],rS 108,rS 109,rB [rT 4 11,rR 4 (c0 13 [(0,cE 14)]),rR 4 (c0 13 [(0,cE 14)]),rR 4 (c0 13 [(0,cE 14)]),rO 7 [(2,cE 10),(4,c0 13 [(0,cE 14)])],rR 4 (c0 13 [(0,cE 14)])],rS 107]
private theorem h110 : checkRefute (okPrefix 110) [4,3,0,2,2,0,1,1,1,0,1,0,0] 13 5 s110 = true := by decide
private def s111 : RefuteTree := rB [rS 54,rS 55,rB [rT 4 11,rS 44,rB [rO 2 [(2,c0 10 [(1,cE 13)])],rR 2 (c0 9 [(1,c0 14 [(0,cE 15)])]),rO 2 [(2,c0 10 [(1,cE 13)])],rR 2 (c0 9 [(1,c0 14 [(0,cE 15)])]),rR 2 (c0 9 [(1,c0 14 [(0,cE 15)])])],rS 45,rS 43],rS 56,rS 53]
private theorem h111 : checkRefute (okPrefix 111) [2,3,0,2,2,0,1,1,1,0,1,0,0] 13 4 s111 = true := by decide
private def s112 : RefuteTree := rB [rT 2 11,rT 6 7,rB [rS 15,rB [rT 4 11,rS 13,rO 5 [(2,c1 10 [(0,cE 12)])],rR 2 (c0 9 [(1,cE 12)])],rS 16,rB [rT 4 11,rS 14,rO 1 [(2,c0 9 [(1,cE 12)])],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]],rS 32]
private theorem h112 : checkRefute (okPrefix 112) [2,0,2,2,0,1,1,1,0,1,0,0] 12 3 s112 = true := by decide
private def s113 : RefuteTree := rB [rT 4 13,rT 3 14,rB [rT 2 16,rT 3 15,rB [rO 7 [(0,cE 13),(2,c1 10 [(0,cE 12)])],rT 5 14,rT 9 10,rO 7 [(0,cE 13),(2,c1 10 [(0,cE 12)])]],rR 2 (cE 9)],rO 1 [(2,cE 9)]]
private theorem h113 : checkRefute (okPrefix 113) [0,1,1,0,2,2,2,2,0,1,1,1,0,1,0,0] 16 3 s113 = true := by decide
private def s114 : RefuteTree := rB [rT 4 13,rO 1 [(2,cE 9)],rB [rT 2 16,rT 3 15,rB [rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rB [rT 4 16,rT 5 15,rT 9 11,rO 5 [(0,cE 8),(2,cE 10)]],rT 9 10,rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])])],rR 2 (cE 9)],rO 1 [(2,cE 9)]]
private theorem h114 : checkRefute (okPrefix 114) [0,1,2,0,2,2,2,2,0,1,1,1,0,1,0,0] 16 3 s114 = true := by decide
private def s115 : RefuteTree := rB [rT 2 13,rB [rS 114,rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rB [rT 4 13,rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]],rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])])],rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rR 2 (c0 9 [(1,cE 12)])]
private theorem h115 : checkRefute (okPrefix 115) [2,0,2,2,2,2,0,1,1,1,0,1,0,0] 14 3 s115 = true := by decide
private def s116 : RefuteTree := rB [rB [rT 4 14,rT 3 15,rO 2 [(2,cE 10)],rR 2 (cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])]
private theorem h116 : checkRefute (okPrefix 116) [1,1,0,2,2,2,2,2,0,1,1,1,0,1,0,0] 16 3 s116 = true := by decide
private def s117 : RefuteTree := rB [rT 1 16,rT 3 14,rB [rT 2 16,rT 3 15,rB [rB [rT 4 16,rT 6 14,rT 9 11,rO 5 [(0,cE 8),(2,cE 10)]],rT 5 14,rT 9 10,rB [rT 4 16,rT 6 14,rT 9 11,rO 5 [(0,cE 8),(2,cE 10)],rO 5 [(0,cE 8),(2,cE 10)]]],rR 2 (cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])]
private theorem h117 : checkRefute (okPrefix 117) [0,1,1,2,2,2,2,2,0,1,1,1,0,1,0,0] 16 3 s117 = true := by decide
private def s118 : RefuteTree := rB [rT 1 16,rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rB [rT 2 16,rT 3 15,rB [rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rB [rT 4 16,rT 5 15,rT 9 11,rO 5 [(0,cE 8),(2,cE 10)]],rT 9 10,rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])])],rR 2 (cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])]
private theorem h118 : checkRefute (okPrefix 118) [0,1,2,2,2,2,2,2,0,1,1,1,0,1,0,0] 16 3 s118 = true := by decide
private def s119 : RefuteTree := rB [rT 4 16,rT 5 15,rT 9 11,rO 5 [(0,cE 8),(2,cE 10)],rO 5 [(0,cE 8),(2,cE 10)],rO 5 [(0,cE 8),(2,cE 10)]]
private theorem h119 : checkRefute (okPrefix 119) [4,2,2,0,1,3,2,2,2,2,2,0,1,1,1,0,1,0,0] 19 5 s119 = true := by decide
private def s120 : RefuteTree := rB [rT 4 16,rT 5 15,rT 9 11,rO 5 [(0,cE 8),(2,cE 10)],rO 5 [(0,cE 8),(2,cE 10)]]
private theorem h120 : checkRefute (okPrefix 120) [0,2,2,0,1,3,2,2,2,2,2,0,1,1,1,0,1,0,0] 19 4 s120 = true := by decide
private def s121 : RefuteTree := rB [rT 2 16,rT 3 15,rB [rS 120,rB [rT 4 16,rT 5 15,rT 9 11,rO 5 [(0,cE 8),(2,cE 10)],rO 5 [(0,cE 8),(2,cE 10)]],rT 9 10,rB [rT 4 16,rT 5 15,rT 9 11,rO 5 [(0,cE 8),(2,cE 10)],rO 5 [(0,cE 8),(2,cE 10)]],rS 119],rR 2 (cE 9),rR 2 (cE 9)]
private theorem h121 : checkRefute (okPrefix 121) [2,0,1,3,2,2,2,2,2,0,1,1,1,0,1,0,0] 17 4 s121 = true := by decide
private def s122 : RefuteTree := rB [rB [rT 1 17,rT 3 15,rO 2 [(2,cE 10)],rR 2 (cE 9),rR 2 (cE 9)],rR 1 (c0 3 [(2,c0 15 [(0,cE 16)])]),rR 1 (c0 3 [(2,c0 15 [(0,cE 16)])]),rR 1 (c0 3 [(2,c0 15 [(0,cE 16)])]),rR 1 (c0 3 [(2,c0 15 [(0,cE 16)])])]
private theorem h122 : checkRefute (okPrefix 122) [1,1,3,2,2,2,2,2,0,1,1,1,0,1,0,0] 16 4 s122 = true := by decide
private def s123 : RefuteTree := rB [rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])]
private theorem h123 : checkRefute (okPrefix 123) [4,1,3,2,2,2,2,2,0,1,1,1,0,1,0,0] 16 5 s123 = true := by decide
private def s124 : RefuteTree := rB [rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])]
private theorem h124 : checkRefute (okPrefix 124) [2,1,3,2,2,2,2,2,0,1,1,1,0,1,0,0] 16 4 s124 = true := by decide
private def s125 : RefuteTree := rB [rB [rT 1 16,rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rS 121,rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])],rS 122,rS 124,rB [rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])],rS 123]
private theorem h125 : checkRefute (okPrefix 125) [1,3,2,2,2,2,2,0,1,1,1,0,1,0,0] 15 4 s125 = true := by decide
private def s126 : RefuteTree := rB [rT 1 14,rB [rT 2 14,rS 116,rB [rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])],rB [rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])]],rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rR 2 (c0 9 [(1,cE 12)])]
private theorem h126 : checkRefute (okPrefix 126) [0,2,2,2,2,2,0,1,1,1,0,1,0,0] 14 3 s126 = true := by decide
private def s127 : RefuteTree := rB [rR 2 (c0 9 [(1,cE 12)]),rB [rS 117,rB [rB [rT 1 17,rT 3 15,rO 2 [(2,cE 10)],rR 2 (cE 9)],rT 3 14,rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])],rR 1 (c0 3 [(2,c0 14 [(0,cE 15)])]),rR 1 (c0 3 [(2,c0 14 [(0,cE 15)])])],rO 5 [(0,cE 8),(2,cE 10)],rR 2 (c0 9 [(1,cE 12)])]
private theorem h127 : checkRefute (okPrefix 127) [1,2,2,2,2,2,0,1,1,1,0,1,0,0] 14 3 s127 = true := by decide
private def s128 : RefuteTree := rB [rR 2 (c0 9 [(1,cE 12)]),rB [rS 118,rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rB [rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,c0 10 [(1,cE 13)])])],rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])])],rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rR 2 (c0 9 [(1,cE 12)])]
private theorem h128 : checkRefute (okPrefix 128) [2,2,2,2,2,2,0,1,1,1,0,1,0,0] 14 3 s128 = true := by decide
private def s129 : RefuteTree := rB [rO 7 [(2,c1 10 [(0,cE 12)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h129 : checkRefute (okPrefix 129) [4,1,0,3,2,2,2,2,0,1,1,1,0,1,0,0] 16 5 s129 = true := by decide
private def s130 : RefuteTree := rB [rO 7 [(2,c1 10 [(0,cE 12)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h130 : checkRefute (okPrefix 130) [1,1,0,3,2,2,2,2,0,1,1,1,0,1,0,0] 16 4 s130 = true := by decide
private def s131 : RefuteTree := rB [rO 7 [(2,c1 10 [(0,cE 12)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h131 : checkRefute (okPrefix 131) [2,1,0,3,2,2,2,2,0,1,1,1,0,1,0,0] 16 4 s131 = true := by decide
private def s132 : RefuteTree := rB [rO 7 [(2,c1 10 [(0,cE 12)]),(3,cE 13)],rT 5 14,rT 9 10,rO 7 [(2,c1 10 [(0,cE 12)]),(3,cE 13)],rO 7 [(2,c1 10 [(0,cE 12)]),(3,cE 13)]]
private theorem h132 : checkRefute (okPrefix 132) [2,2,0,1,1,3,2,2,2,2,0,1,1,1,0,1,0,0] 18 4 s132 = true := by decide
private def s133 : RefuteTree := rB [rB [rT 1 16,rT 3 14,rB [rT 2 16,rT 3 15,rS 132,rR 2 (cE 9),rR 2 (cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]],rR 1 (c0 3 [(2,c0 14 [(0,cE 15)])]),rR 1 (c0 3 [(2,c0 14 [(0,cE 15)])]),rR 1 (c0 3 [(2,c0 14 [(0,cE 15)])]),rR 1 (c0 3 [(2,c0 14 [(0,cE 15)])])]
private theorem h133 : checkRefute (okPrefix 133) [1,1,3,2,2,2,2,0,1,1,1,0,1,0,0] 15 4 s133 = true := by decide
private def s134 : RefuteTree := rB [rT 1 16,rO 1 [(2,cE 9)],rB [rT 2 16,rT 3 15,rB [rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rB [rT 4 16,rT 5 15,rT 9 11,rO 5 [(0,cE 8),(2,cE 10)],rO 5 [(0,cE 8),(2,cE 10)]],rT 9 10,rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])])],rR 2 (cE 9),rR 2 (cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h134 : checkRefute (okPrefix 134) [0,1,2,3,2,2,2,2,0,1,1,1,0,1,0,0] 16 4 s134 = true := by decide
private def s135 : RefuteTree := rB [rS 134,rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rB [rB [rT 1 17,rT 3 15,rO 2 [(2,cE 10)],rR 2 (cE 9),rR 2 (cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]],rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])])]
private theorem h135 : checkRefute (okPrefix 135) [1,2,3,2,2,2,2,0,1,1,1,0,1,0,0] 15 4 s135 = true := by decide
private def s136 : RefuteTree := rB [rT 1 14,rB [rT 2 14,rS 130,rS 131,rB [rO 7 [(2,c1 10 [(0,cE 12)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]],rS 129],rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h136 : checkRefute (okPrefix 136) [0,3,2,2,2,2,0,1,1,1,0,1,0,0] 14 4 s136 = true := by decide
private def s137 : RefuteTree := rB [rR 2 (c0 9 [(1,cE 12)]),rS 133,rO 5 [(0,cE 8),(2,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h137 : checkRefute (okPrefix 137) [1,3,2,2,2,2,0,1,1,1,0,1,0,0] 14 4 s137 = true := by decide
private def s138 : RefuteTree := rB [rR 2 (c0 9 [(1,cE 12)]),rS 135,rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h138 : checkRefute (okPrefix 138) [2,3,2,2,2,2,0,1,1,1,0,1,0,0] 14 4 s138 = true := by decide
private def s139 : RefuteTree := rB [rT 1 13,rB [rT 2 13,rB [rS 113,rB [rT 4 13,rT 3 14,rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]],rI 5 [(2,c0 14 [(0,cE 15)])],rI 5 [(2,c0 14 [(0,cE 15)])]],rO 5 [(0,cE 8),(2,cE 10)],rR 2 (c0 9 [(1,cE 12)])],rS 115,rO 7 [(2,c1 10 [(0,cE 12)])]]
private theorem h139 : checkRefute (okPrefix 139) [0,2,2,2,2,0,1,1,1,0,1,0,0] 13 3 s139 = true := by decide
private def s140 : RefuteTree := rB [rS 136,rS 137,rS 138,rO 7 [(2,c1 10 [(0,cE 12)])],rO 7 [(2,c1 10 [(0,cE 12)])]]
private theorem h140 : checkRefute (okPrefix 140) [3,2,2,2,2,0,1,1,1,0,1,0,0] 13 4 s140 = true := by decide
private def s141 : RefuteTree := rB [rT 4 8,rT 5 7,rB [rS 139,rT 6 7,rB [rS 126,rS 127,rS 128,rB [rR 2 (c0 9 [(1,cE 12)]),rS 125,rO 3 [(0,cE 8),(2,c1 9 [(0,cE 10)])],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]],rS 140],rO 5 [(0,cE 8),(2,c0 10 [(0,cE 11)])]]
private theorem h141 : checkRefute (okPrefix 141) [2,2,2,0,1,1,1,0,1,0,0] 11 3 s141 = true := by decide
private def s142 : RefuteTree := rB [rT 2 14,rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h142 : checkRefute (okPrefix 142) [1,0,2,2,0,3,2,0,1,1,1,0,1,0,0] 15 4 s142 = true := by decide
private def s143 : RefuteTree := rB [rT 2 14,rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h143 : checkRefute (okPrefix 143) [2,0,2,2,0,3,2,0,1,1,1,0,1,0,0] 15 4 s143 = true := by decide
private def s144 : RefuteTree := rB [rT 1 16,rT 3 14,rO 7 [(2,c1 12 [(0,cE 13)]),(3,cE 10)],rR 2 (c0 9 [(0,cE 13)]),rR 2 (c0 9 [(0,cE 13)])]
private theorem h144 : checkRefute (okPrefix 144) [0,1,1,2,2,0,3,2,0,1,1,1,0,1,0,0] 16 4 s144 = true := by decide
private def s145 : RefuteTree := rB [rO 8 [(2,c1 9 [(1,cE 12)]),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h145 : checkRefute (okPrefix 145) [2,1,2,2,0,3,2,0,1,1,1,0,1,0,0] 15 4 s145 = true := by decide
private def s146 : RefuteTree := rB [rS 144,rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h146 : checkRefute (okPrefix 146) [1,1,2,2,0,3,2,0,1,1,1,0,1,0,0] 15 4 s146 = true := by decide
private def s147 : RefuteTree := rB [rT 1 16,rR 2 (c0 9 [(0,cE 13)]),rO 6 [(0,cE 11),(2,c0 9 [(0,cE 13)])],rR 2 (c0 9 [(0,cE 13)]),rR 2 (c0 9 [(0,cE 13)])]
private theorem h147 : checkRefute (okPrefix 147) [0,1,2,2,2,0,3,2,0,1,1,1,0,1,0,0] 16 4 s147 = true := by decide
private def s148 : RefuteTree := rB [rS 147,rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rO 8 [(2,cE 9),(3,cE 10)],rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])])]
private theorem h148 : checkRefute (okPrefix 148) [1,2,2,2,0,3,2,0,1,1,1,0,1,0,0] 15 4 s148 = true := by decide
private def s149 : RefuteTree := rB [rT 4 11,rS 148,rO 1 [(2,c0 9 [(1,cE 12)])],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h149 : checkRefute (okPrefix 149) [2,2,2,0,3,2,0,1,1,1,0,1,0,0] 14 4 s149 = true := by decide
private def s150 : RefuteTree := rB [rT 4 11,rS 142,rS 143,rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h150 : checkRefute (okPrefix 150) [0,2,2,0,3,2,0,1,1,1,0,1,0,0] 14 4 s150 = true := by decide
private def s151 : RefuteTree := rB [rT 2 14,rO 8 [(2,c1 9 [(1,cE 12)])],rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,c1 9 [(1,cE 12)])],rR 3 (c0 10 [(1,cE 13)])]
private theorem h151 : checkRefute (okPrefix 151) [1,0,3,2,0,3,2,0,1,1,1,0,1,0,0] 15 4 s151 = true := by decide
private def s152 : RefuteTree := rB [rT 2 14,rO 8 [(2,c1 9 [(1,cE 12)])],rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,c1 9 [(1,cE 12)])],rR 3 (c0 10 [(1,cE 13)])]
private theorem h152 : checkRefute (okPrefix 152) [2,0,3,2,0,3,2,0,1,1,1,0,1,0,0] 15 4 s152 = true := by decide
private def s153 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,c1 9 [(1,cE 12)])],rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,c1 9 [(1,cE 12)])],rR 3 (c0 10 [(1,cE 13)])]
private theorem h153 : checkRefute (okPrefix 153) [1,1,3,2,0,3,2,0,1,1,1,0,1,0,0] 15 4 s153 = true := by decide
private def s154 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,c1 9 [(1,cE 12)])],rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,c1 9 [(1,cE 12)])],rR 3 (c0 10 [(1,cE 13)])]
private theorem h154 : checkRefute (okPrefix 154) [2,1,3,2,0,3,2,0,1,1,1,0,1,0,0] 15 4 s154 = true := by decide
private def s155 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,c1 9 [(1,cE 12)])],rR 3 (c0 10 [(1,cE 13)]),rO 2 [(3,c0 10 [(1,cE 13)])],rR 3 (c0 10 [(1,cE 13)])]
private theorem h155 : checkRefute (okPrefix 155) [1,3,3,2,0,3,2,0,1,1,1,0,1,0,0] 15 4 s155 = true := by decide
private def s156 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,c1 9 [(1,cE 12)])],rR 3 (c0 10 [(1,cE 13)]),rO 2 [(3,c0 10 [(1,cE 13)])],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h156 : checkRefute (okPrefix 156) [1,4,3,2,0,3,2,0,1,1,1,0,1,0,0] 15 5 s156 = true := by decide
private def s157 : RefuteTree := rB [rT 4 11,rB [rR 3 (c0 10 [(1,cE 13)]),rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rR 3 (c0 10 [(1,cE 13)]),rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])])],rO 1 [(2,c0 9 [(1,cE 12)])],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h157 : checkRefute (okPrefix 157) [2,3,2,0,3,2,0,1,1,1,0,1,0,0] 14 4 s157 = true := by decide
private def s158 : RefuteTree := rB [rT 4 11,rS 156,rO 1 [(2,c0 9 [(1,cE 12)])],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h158 : checkRefute (okPrefix 158) [4,3,2,0,3,2,0,1,1,1,0,1,0,0] 14 5 s158 = true := by decide
private def s159 : RefuteTree := rB [rT 2 14,rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h159 : checkRefute (okPrefix 159) [1,0,4,2,0,3,2,0,1,1,1,0,1,0,0] 15 5 s159 = true := by decide
private def s160 : RefuteTree := rB [rT 2 14,rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h160 : checkRefute (okPrefix 160) [2,0,4,2,0,3,2,0,1,1,1,0,1,0,0] 15 5 s160 = true := by decide
private def s161 : RefuteTree := rB [rT 1 16,rT 3 14,rB [rT 2 16,rT 3 15,rO 2 [(3,cE 10)],rR 2 (cE 9),rR 2 (cE 9),rR 2 (cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h161 : checkRefute (okPrefix 161) [0,1,1,4,2,0,3,2,0,1,1,1,0,1,0,0] 16 5 s161 = true := by decide
private def s162 : RefuteTree := rB [rO 8 [(2,c1 9 [(1,cE 12)]),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h162 : checkRefute (okPrefix 162) [2,1,4,2,0,3,2,0,1,1,1,0,1,0,0] 15 5 s162 = true := by decide
private def s163 : RefuteTree := rB [rS 161,rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h163 : checkRefute (okPrefix 163) [1,1,4,2,0,3,2,0,1,1,1,0,1,0,0] 15 5 s163 = true := by decide
private def s164 : RefuteTree := rB [rT 1 16,rO 1 [(2,cE 9)],rO 7 [(2,cE 12),(3,cE 10)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h164 : checkRefute (okPrefix 164) [0,1,2,4,2,0,3,2,0,1,1,1,0,1,0,0] 16 5 s164 = true := by decide
private def s165 : RefuteTree := rB [rS 164,rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rO 7 [(2,c0 12 [(0,cE 14)]),(3,cE 10)],rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])])]
private theorem h165 : checkRefute (okPrefix 165) [1,2,4,2,0,3,2,0,1,1,1,0,1,0,0] 15 5 s165 = true := by decide
private def s166 : RefuteTree := rB [rT 1 16,rO 1 [(2,cE 9)],rO 7 [(2,cE 12),(3,cE 10)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h166 : checkRefute (okPrefix 166) [0,1,3,4,2,0,3,2,0,1,1,1,0,1,0,0] 16 5 s166 = true := by decide
private def s167 : RefuteTree := rB [rS 166,rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h167 : checkRefute (okPrefix 167) [1,3,4,2,0,3,2,0,1,1,1,0,1,0,0] 15 5 s167 = true := by decide
private def s168 : RefuteTree := rB [rT 1 16,rO 1 [(2,cE 9)],rO 7 [(2,cE 12),(3,cE 10)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h168 : checkRefute (okPrefix 168) [0,1,5,4,2,0,3,2,0,1,1,1,0,1,0,0] 16 6 s168 = true := by decide
private def s169 : RefuteTree := rB [rS 168,rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h169 : checkRefute (okPrefix 169) [1,5,4,2,0,3,2,0,1,1,1,0,1,0,0] 15 6 s169 = true := by decide
private def s170 : RefuteTree := rB [rT 4 11,rS 169,rO 1 [(2,c0 9 [(1,cE 12)])],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h170 : checkRefute (okPrefix 170) [5,4,2,0,3,2,0,1,1,1,0,1,0,0] 14 6 s170 = true := by decide
private def s171 : RefuteTree := rB [rT 4 11,rR 4 (c0 13 [(0,cE 14)]),rR 4 (c0 13 [(0,cE 14)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h171 : checkRefute (okPrefix 171) [4,4,2,0,3,2,0,1,1,1,0,1,0,0] 14 5 s171 = true := by decide
private def s172 : RefuteTree := rB [rT 4 11,rS 165,rO 1 [(2,c0 9 [(1,cE 12)])],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h172 : checkRefute (okPrefix 172) [2,4,2,0,3,2,0,1,1,1,0,1,0,0] 14 5 s172 = true := by decide
private def s173 : RefuteTree := rB [rS 150,rB [rT 4 11,rS 146,rS 145,rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])],rS 149,rO 7 [(2,c0 12 [(0,cE 13)]),(3,cE 10)],rO 7 [(2,c0 12 [(0,cE 13)]),(3,cE 10)]]
private theorem h173 : checkRefute (okPrefix 173) [2,2,0,3,2,0,1,1,1,0,1,0,0] 13 4 s173 = true := by decide
private def s174 : RefuteTree := rB [rB [rT 4 11,rS 159,rS 160,rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])],rB [rT 4 11,rS 163,rS 162,rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])],rS 172,rB [rT 4 11,rS 167,rO 1 [(2,c0 9 [(1,cE 12)])],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])],rS 171,rS 170]
private theorem h174 : checkRefute (okPrefix 174) [4,2,0,3,2,0,1,1,1,0,1,0,0] 13 5 s174 = true := by decide
private def s175 : RefuteTree := rB [rO 7 [(3,c1 10 [(0,cE 12)])],rR 2 (c0 9 [(0,cE 13)]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,cE 13)]),rR 2 (c0 9 [(0,cE 13)])]
private theorem h175 : checkRefute (okPrefix 175) [1,1,0,2,3,0,3,2,0,1,1,1,0,1,0,0] 16 4 s175 = true := by decide
private def s176 : RefuteTree := rB [rO 3 [(0,cE 8),(2,cE 9),(3,cE 10)],rR 2 (c0 9 [(0,cE 13)]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,cE 13)]),rR 2 (c0 9 [(0,cE 13)])]
private theorem h176 : checkRefute (okPrefix 176) [1,2,0,2,3,0,3,2,0,1,1,1,0,1,0,0] 16 4 s176 = true := by decide
private def s177 : RefuteTree := rB [rO 3 [(0,cE 8),(2,cE 9),(3,cE 10)],rR 2 (c0 9 [(0,cE 13)]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,cE 13)]),rR 2 (c0 9 [(0,cE 13)])]
private theorem h177 : checkRefute (okPrefix 177) [1,3,0,2,3,0,3,2,0,1,1,1,0,1,0,0] 16 4 s177 = true := by decide
private def s178 : RefuteTree := rB [rO 3 [(0,cE 8),(2,cE 9),(3,cE 10)],rR 2 (c0 9 [(0,cE 13)]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,cE 13)]),rR 2 (c0 9 [(0,cE 13)]),rR 2 (c0 9 [(0,cE 13)])]
private theorem h178 : checkRefute (okPrefix 178) [1,4,0,2,3,0,3,2,0,1,1,1,0,1,0,0] 16 5 s178 = true := by decide
private def s179 : RefuteTree := rB [rT 2 14,rS 178,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h179 : checkRefute (okPrefix 179) [4,0,2,3,0,3,2,0,1,1,1,0,1,0,0] 15 5 s179 = true := by decide
private def s180 : RefuteTree := rB [rT 2 14,rS 175,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h180 : checkRefute (okPrefix 180) [1,0,2,3,0,3,2,0,1,1,1,0,1,0,0] 15 4 s180 = true := by decide
private def s181 : RefuteTree := rB [rT 2 14,rS 176,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h181 : checkRefute (okPrefix 181) [2,0,2,3,0,3,2,0,1,1,1,0,1,0,0] 15 4 s181 = true := by decide
private def s182 : RefuteTree := rB [rB [rT 1 17,rT 3 15,rO 2 [(3,cE 10)],rR 2 (cE 9),rR 2 (cE 9)],rR 2 (c0 9 [(0,cE 13)]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,cE 13)]),rR 2 (c0 9 [(0,cE 13)])]
private theorem h182 : checkRefute (okPrefix 182) [1,1,3,2,3,0,3,2,0,1,1,1,0,1,0,0] 16 4 s182 = true := by decide
private def s183 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rS 182,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h183 : checkRefute (okPrefix 183) [1,3,2,3,0,3,2,0,1,1,1,0,1,0,0] 15 4 s183 = true := by decide
private def s184 : RefuteTree := rB [rT 4 11,rS 180,rS 181,rB [rT 2 14,rS 177,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]],rS 179]
private theorem h184 : checkRefute (okPrefix 184) [0,2,3,0,3,2,0,1,1,1,0,1,0,0] 14 4 s184 = true := by decide
private def s185 : RefuteTree := rB [rT 2 14,rB [rO 3 [(0,cE 8),(2,cE 9),(3,cE 10)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h185 : checkRefute (okPrefix 185) [4,0,3,3,0,3,2,0,1,1,1,0,1,0,0] 15 5 s185 = true := by decide
private def s186 : RefuteTree := rB [rT 2 14,rB [rB [rT 4 14,rT 3 15,rO 2 [(3,cE 10)],rR 2 (cE 9),rR 2 (cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 10 [(1,cE 13)])]
private theorem h186 : checkRefute (okPrefix 186) [1,0,3,3,0,3,2,0,1,1,1,0,1,0,0] 15 4 s186 = true := by decide
private def s187 : RefuteTree := rB [rT 2 14,rB [rO 3 [(0,cE 8),(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,c0 13 [(0,cE 15)])]),rR 3 (c0 10 [(1,c0 13 [(0,cE 15)])]),rO 1 [(2,cE 9)],rR 3 (c0 10 [(1,c0 13 [(0,cE 15)])])],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 10 [(1,cE 13)])]
private theorem h187 : checkRefute (okPrefix 187) [3,0,3,3,0,3,2,0,1,1,1,0,1,0,0] 15 4 s187 = true := by decide
private def s188 : RefuteTree := rB [rT 4 11,rS 186,rB [rT 2 14,rB [rO 3 [(0,cE 8),(2,cE 9),(3,cE 10)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 10 [(1,cE 13)])],rS 187,rS 185]
private theorem h188 : checkRefute (okPrefix 188) [0,3,3,0,3,2,0,1,1,1,0,1,0,0] 14 4 s188 = true := by decide
private def s189 : RefuteTree := rB [rO 7 [(3,c1 10 [(0,cE 12)])],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h189 : checkRefute (okPrefix 189) [1,1,0,4,3,0,3,2,0,1,1,1,0,1,0,0] 16 5 s189 = true := by decide
private def s190 : RefuteTree := rB [rO 3 [(0,cE 8),(2,cE 9),(3,cE 10)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h190 : checkRefute (okPrefix 190) [1,2,0,4,3,0,3,2,0,1,1,1,0,1,0,0] 16 5 s190 = true := by decide
private def s191 : RefuteTree := rB [rO 3 [(0,cE 8),(2,cE 9),(3,cE 10)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h191 : checkRefute (okPrefix 191) [1,3,0,4,3,0,3,2,0,1,1,1,0,1,0,0] 16 5 s191 = true := by decide
private def s192 : RefuteTree := rB [rO 3 [(0,cE 8),(2,cE 9),(3,cE 10)],rR 4 (c0 13 [(0,cE 15)]),rR 4 (c0 13 [(0,cE 15)]),rR 4 (c0 13 [(0,cE 15)]),rO 1 [(2,cE 9)],rR 4 (c0 13 [(0,cE 15)])]
private theorem h192 : checkRefute (okPrefix 192) [1,4,0,4,3,0,3,2,0,1,1,1,0,1,0,0] 16 5 s192 = true := by decide
private def s193 : RefuteTree := rB [rO 3 [(0,cE 8),(2,cE 9),(3,cE 10)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h193 : checkRefute (okPrefix 193) [1,5,0,4,3,0,3,2,0,1,1,1,0,1,0,0] 16 6 s193 = true := by decide
private def s194 : RefuteTree := rB [rT 2 14,rS 193,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h194 : checkRefute (okPrefix 194) [5,0,4,3,0,3,2,0,1,1,1,0,1,0,0] 15 6 s194 = true := by decide
private def s195 : RefuteTree := rB [rT 2 14,rS 189,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h195 : checkRefute (okPrefix 195) [1,0,4,3,0,3,2,0,1,1,1,0,1,0,0] 15 5 s195 = true := by decide
private def s196 : RefuteTree := rB [rT 2 14,rS 190,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h196 : checkRefute (okPrefix 196) [2,0,4,3,0,3,2,0,1,1,1,0,1,0,0] 15 5 s196 = true := by decide
private def s197 : RefuteTree := rB [rT 2 14,rS 191,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h197 : checkRefute (okPrefix 197) [3,0,4,3,0,3,2,0,1,1,1,0,1,0,0] 15 5 s197 = true := by decide
private def s198 : RefuteTree := rB [rB [rT 1 17,rT 3 15,rO 2 [(3,cE 10)],rR 2 (cE 9),rR 2 (cE 9),rR 2 (cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h198 : checkRefute (okPrefix 198) [1,1,3,4,3,0,3,2,0,1,1,1,0,1,0,0] 16 5 s198 = true := by decide
private def s199 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rS 198,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h199 : checkRefute (okPrefix 199) [1,3,4,3,0,3,2,0,1,1,1,0,1,0,0] 15 5 s199 = true := by decide
private def s200 : RefuteTree := rB [rT 4 11,rS 195,rS 196,rS 197,rB [rT 2 14,rS 192,rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]],rS 194]
private theorem h200 : checkRefute (okPrefix 200) [0,4,3,0,3,2,0,1,1,1,0,1,0,0] 14 5 s200 = true := by decide
private def s201 : RefuteTree := rB [rS 200,rR 3 (c0 10 [(0,cE 12)]),rR 3 (c0 10 [(0,cE 12)]),rB [rT 4 11,rS 199,rO 5 [(3,c1 10 [(0,cE 12)])],rO 5 [(3,c1 10 [(0,cE 12)])],rO 5 [(3,c1 10 [(0,cE 12)])],rO 5 [(3,c1 10 [(0,cE 12)])]],rR 3 (c0 10 [(0,cE 12)]),rR 3 (c0 10 [(0,cE 12)])]
private theorem h201 : checkRefute (okPrefix 201) [4,3,0,3,2,0,1,1,1,0,1,0,0] 13 5 s201 = true := by decide
private def s202 : RefuteTree := rB [rS 184,rR 3 (c0 10 [(0,cE 12)]),rR 3 (c0 10 [(0,cE 12)]),rB [rT 4 11,rS 183,rO 5 [(3,c1 10 [(0,cE 12)])],rO 5 [(3,c1 10 [(0,cE 12)])],rO 5 [(3,c1 10 [(0,cE 12)])]],rR 3 (c0 10 [(0,cE 12)])]
private theorem h202 : checkRefute (okPrefix 202) [2,3,0,3,2,0,1,1,1,0,1,0,0] 13 4 s202 = true := by decide
private def s203 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h203 : checkRefute (okPrefix 203) [5,0,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s203 = true := by decide
private def s204 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h204 : checkRefute (okPrefix 204) [1,0,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s204 = true := by decide
private def s205 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h205 : checkRefute (okPrefix 205) [2,0,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s205 = true := by decide
private def s206 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h206 : checkRefute (okPrefix 206) [3,0,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s206 = true := by decide
private def s207 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h207 : checkRefute (okPrefix 207) [4,0,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s207 = true := by decide
private def s208 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h208 : checkRefute (okPrefix 208) [5,1,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s208 = true := by decide
private def s209 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h209 : checkRefute (okPrefix 209) [1,1,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s209 = true := by decide
private def s210 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h210 : checkRefute (okPrefix 210) [2,1,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s210 = true := by decide
private def s211 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h211 : checkRefute (okPrefix 211) [3,1,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s211 = true := by decide
private def s212 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h212 : checkRefute (okPrefix 212) [4,1,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s212 = true := by decide
private def s213 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h213 : checkRefute (okPrefix 213) [5,3,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s213 = true := by decide
private def s214 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h214 : checkRefute (okPrefix 214) [1,3,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s214 = true := by decide
private def s215 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h215 : checkRefute (okPrefix 215) [2,3,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s215 = true := by decide
private def s216 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h216 : checkRefute (okPrefix 216) [3,3,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s216 = true := by decide
private def s217 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h217 : checkRefute (okPrefix 217) [4,3,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s217 = true := by decide
private def s218 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rO 6 [(0,cE 11),(2,cE 9)],rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)])]
private theorem h218 : checkRefute (okPrefix 218) [5,4,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s218 = true := by decide
private def s219 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rO 6 [(0,cE 11),(2,cE 9)],rR 4 (c0 12 [(0,cE 14)])]
private theorem h219 : checkRefute (okPrefix 219) [1,4,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s219 = true := by decide
private def s220 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rO 6 [(0,cE 11),(2,cE 9)],rR 4 (c0 12 [(0,cE 14)])]
private theorem h220 : checkRefute (okPrefix 220) [2,4,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s220 = true := by decide
private def s221 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rO 6 [(0,cE 11),(2,cE 9)],rR 4 (c0 12 [(0,cE 14)])]
private theorem h221 : checkRefute (okPrefix 221) [3,4,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s221 = true := by decide
private def s222 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h222 : checkRefute (okPrefix 222) [6,5,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 7 s222 = true := by decide
private def s223 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h223 : checkRefute (okPrefix 223) [1,5,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s223 = true := by decide
private def s224 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h224 : checkRefute (okPrefix 224) [2,5,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s224 = true := by decide
private def s225 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h225 : checkRefute (okPrefix 225) [3,5,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s225 = true := by decide
private def s226 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h226 : checkRefute (okPrefix 226) [4,5,2,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s226 = true := by decide
private def s227 : RefuteTree := rB [rT 4 11,rO 7 [(2,c0 13 [(0,cE 14)]),(3,cE 10)],rO 7 [(2,c0 13 [(0,cE 14)]),(3,cE 10)],rO 7 [(2,c0 13 [(0,cE 14)]),(3,cE 10)],rO 7 [(2,c0 13 [(0,cE 14)]),(3,cE 10)],rO 7 [(2,c0 13 [(0,cE 14)]),(3,cE 10)]]
private theorem h227 : checkRefute (okPrefix 227) [2,2,4,0,3,2,0,1,1,1,0,1,0,0] 14 5 s227 = true := by decide
private def s228 : RefuteTree := rB [rT 4 11,rS 223,rS 224,rS 225,rS 226,rB [rO 6 [(0,cE 11),(2,cE 9)],rR 5 (c0 14 [(0,cE 15)]),rR 5 (c0 14 [(0,cE 15)]),rR 5 (c0 14 [(0,cE 15)]),rR 5 (c0 14 [(0,cE 15)]),rO 6 [(0,cE 11),(2,cE 9)],rR 5 (c0 14 [(0,cE 15)])],rS 222]
private theorem h228 : checkRefute (okPrefix 228) [5,2,4,0,3,2,0,1,1,1,0,1,0,0] 14 6 s228 = true := by decide
private def s229 : RefuteTree := rB [rT 4 11,rS 219,rS 220,rS 221,rB [rO 6 [(0,cE 11),(2,cE 9)],rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rO 6 [(0,cE 11),(2,cE 9)],rR 4 (c0 12 [(0,cE 14)])],rS 218]
private theorem h229 : checkRefute (okPrefix 229) [4,2,4,0,3,2,0,1,1,1,0,1,0,0] 14 5 s229 = true := by decide
private def s230 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h230 : checkRefute (okPrefix 230) [5,0,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s230 = true := by decide
private def s231 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h231 : checkRefute (okPrefix 231) [1,0,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s231 = true := by decide
private def s232 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h232 : checkRefute (okPrefix 232) [2,0,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s232 = true := by decide
private def s233 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h233 : checkRefute (okPrefix 233) [3,0,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s233 = true := by decide
private def s234 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h234 : checkRefute (okPrefix 234) [4,0,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s234 = true := by decide
private def s235 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h235 : checkRefute (okPrefix 235) [5,1,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s235 = true := by decide
private def s236 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h236 : checkRefute (okPrefix 236) [1,1,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s236 = true := by decide
private def s237 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h237 : checkRefute (okPrefix 237) [2,1,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s237 = true := by decide
private def s238 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h238 : checkRefute (okPrefix 238) [3,1,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s238 = true := by decide
private def s239 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(0,cE 11),(2,cE 9)],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h239 : checkRefute (okPrefix 239) [4,1,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s239 = true := by decide
private def s240 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 2 [(3,c0 10 [(1,cE 13)])],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h240 : checkRefute (okPrefix 240) [5,2,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s240 = true := by decide
private def s241 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 2 [(3,c0 10 [(1,cE 13)])],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h241 : checkRefute (okPrefix 241) [1,2,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s241 = true := by decide
private def s242 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 2 [(3,c0 10 [(1,cE 13)])],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h242 : checkRefute (okPrefix 242) [3,2,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s242 = true := by decide
private def s243 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 2 [(3,c0 10 [(1,cE 13)])],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h243 : checkRefute (okPrefix 243) [4,2,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s243 = true := by decide
private def s244 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 2 [(3,c0 10 [(1,cE 13)])],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h244 : checkRefute (okPrefix 244) [5,3,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s244 = true := by decide
private def s245 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 2 [(3,c0 10 [(1,cE 13)])],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h245 : checkRefute (okPrefix 245) [1,3,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s245 = true := by decide
private def s246 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 2 [(3,c0 10 [(1,cE 13)])],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h246 : checkRefute (okPrefix 246) [2,3,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s246 = true := by decide
private def s247 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 2 [(3,c0 10 [(1,cE 13)])],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h247 : checkRefute (okPrefix 247) [3,3,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s247 = true := by decide
private def s248 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 2 [(3,c0 10 [(1,cE 13)])],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h248 : checkRefute (okPrefix 248) [4,3,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s248 = true := by decide
private def s249 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rR 4 (c0 12 [(0,cE 14)]),rR 3 (c0 10 [(1,cE 13)]),rR 4 (c0 12 [(0,cE 14)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h249 : checkRefute (okPrefix 249) [5,4,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s249 = true := by decide
private def s250 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rR 4 (c0 12 [(0,cE 14)]),rR 3 (c0 10 [(1,cE 13)]),rR 4 (c0 12 [(0,cE 14)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h250 : checkRefute (okPrefix 250) [1,4,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s250 = true := by decide
private def s251 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rR 4 (c0 12 [(0,cE 14)]),rR 3 (c0 10 [(1,cE 13)]),rR 4 (c0 12 [(0,cE 14)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h251 : checkRefute (okPrefix 251) [2,4,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s251 = true := by decide
private def s252 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 2 [(3,c0 10 [(1,cE 13)])],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h252 : checkRefute (okPrefix 252) [6,5,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 7 s252 = true := by decide
private def s253 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 2 [(3,c0 10 [(1,cE 13)])],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h253 : checkRefute (okPrefix 253) [1,5,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s253 = true := by decide
private def s254 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 2 [(3,c0 10 [(1,cE 13)])],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h254 : checkRefute (okPrefix 254) [2,5,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s254 = true := by decide
private def s255 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 2 [(3,c0 10 [(1,cE 13)])],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h255 : checkRefute (okPrefix 255) [3,5,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s255 = true := by decide
private def s256 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 2 [(3,c0 10 [(1,cE 13)])],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h256 : checkRefute (okPrefix 256) [4,5,3,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s256 = true := by decide
private def s257 : RefuteTree := rB [rT 4 11,rS 250,rS 251,rB [rR 3 (c0 10 [(1,cE 13)]),rR 4 (c0 12 [(0,cE 14)]),rR 3 (c0 10 [(1,cE 13)]),rR 4 (c0 12 [(0,cE 14)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])],rB [rR 3 (c0 10 [(1,cE 13)]),rR 4 (c0 12 [(0,cE 14)]),rR 3 (c0 10 [(1,cE 13)]),rR 4 (c0 12 [(0,cE 14)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])],rS 249]
private theorem h257 : checkRefute (okPrefix 257) [4,3,4,0,3,2,0,1,1,1,0,1,0,0] 14 5 s257 = true := by decide
private def s258 : RefuteTree := rB [rT 4 11,rS 253,rS 254,rS 255,rS 256,rB [rR 3 (c0 10 [(1,cE 13)]),rR 5 (c0 14 [(0,cE 15)]),rR 3 (c0 10 [(1,cE 13)]),rR 5 (c0 14 [(0,cE 15)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])],rS 252]
private theorem h258 : checkRefute (okPrefix 258) [5,3,4,0,3,2,0,1,1,1,0,1,0,0] 14 6 s258 = true := by decide
private def s259 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h259 : checkRefute (okPrefix 259) [5,0,4,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s259 = true := by decide
private def s260 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h260 : checkRefute (okPrefix 260) [1,0,4,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s260 = true := by decide
private def s261 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h261 : checkRefute (okPrefix 261) [2,0,4,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s261 = true := by decide
private def s262 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h262 : checkRefute (okPrefix 262) [3,0,4,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s262 = true := by decide
private def s263 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h263 : checkRefute (okPrefix 263) [4,0,4,4,0,3,2,0,1,1,1,0,1,0,0] 15 5 s263 = true := by decide
private def s264 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h264 : checkRefute (okPrefix 264) [6,0,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 7 s264 = true := by decide
private def s265 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h265 : checkRefute (okPrefix 265) [1,0,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s265 = true := by decide
private def s266 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h266 : checkRefute (okPrefix 266) [2,0,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s266 = true := by decide
private def s267 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h267 : checkRefute (okPrefix 267) [3,0,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s267 = true := by decide
private def s268 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h268 : checkRefute (okPrefix 268) [4,0,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s268 = true := by decide
private def s269 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h269 : checkRefute (okPrefix 269) [5,0,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s269 = true := by decide
private def s270 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h270 : checkRefute (okPrefix 270) [6,1,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 7 s270 = true := by decide
private def s271 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h271 : checkRefute (okPrefix 271) [1,1,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s271 = true := by decide
private def s272 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h272 : checkRefute (okPrefix 272) [2,1,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s272 = true := by decide
private def s273 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h273 : checkRefute (okPrefix 273) [3,1,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s273 = true := by decide
private def s274 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h274 : checkRefute (okPrefix 274) [4,1,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s274 = true := by decide
private def s275 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h275 : checkRefute (okPrefix 275) [5,1,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s275 = true := by decide
private def s276 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h276 : checkRefute (okPrefix 276) [6,2,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 7 s276 = true := by decide
private def s277 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h277 : checkRefute (okPrefix 277) [1,2,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s277 = true := by decide
private def s278 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h278 : checkRefute (okPrefix 278) [3,2,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s278 = true := by decide
private def s279 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h279 : checkRefute (okPrefix 279) [4,2,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s279 = true := by decide
private def s280 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h280 : checkRefute (okPrefix 280) [5,2,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s280 = true := by decide
private def s281 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h281 : checkRefute (okPrefix 281) [6,3,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 7 s281 = true := by decide
private def s282 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h282 : checkRefute (okPrefix 282) [1,3,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s282 = true := by decide
private def s283 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h283 : checkRefute (okPrefix 283) [2,3,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s283 = true := by decide
private def s284 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h284 : checkRefute (okPrefix 284) [3,3,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s284 = true := by decide
private def s285 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h285 : checkRefute (okPrefix 285) [4,3,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s285 = true := by decide
private def s286 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h286 : checkRefute (okPrefix 286) [5,3,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s286 = true := by decide
private def s287 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rO 6 [(0,cE 11),(2,cE 9)],rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)])]
private theorem h287 : checkRefute (okPrefix 287) [6,4,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 7 s287 = true := by decide
private def s288 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rO 6 [(0,cE 11),(2,cE 9)],rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)])]
private theorem h288 : checkRefute (okPrefix 288) [1,4,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s288 = true := by decide
private def s289 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rO 6 [(0,cE 11),(2,cE 9)],rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)])]
private theorem h289 : checkRefute (okPrefix 289) [2,4,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s289 = true := by decide
private def s290 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rO 6 [(0,cE 11),(2,cE 9)],rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)])]
private theorem h290 : checkRefute (okPrefix 290) [3,4,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s290 = true := by decide
private def s291 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rO 6 [(0,cE 11),(2,cE 9)],rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)])]
private theorem h291 : checkRefute (okPrefix 291) [4,4,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 6 s291 = true := by decide
private def s292 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h292 : checkRefute (okPrefix 292) [7,6,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 8 s292 = true := by decide
private def s293 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h293 : checkRefute (okPrefix 293) [1,6,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 7 s293 = true := by decide
private def s294 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h294 : checkRefute (okPrefix 294) [2,6,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 7 s294 = true := by decide
private def s295 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h295 : checkRefute (okPrefix 295) [3,6,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 7 s295 = true := by decide
private def s296 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h296 : checkRefute (okPrefix 296) [4,6,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 7 s296 = true := by decide
private def s297 : RefuteTree := rB [rO 6 [(0,cE 11),(2,cE 9)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)],rO 6 [(0,cE 11),(2,cE 9)]]
private theorem h297 : checkRefute (okPrefix 297) [5,6,5,4,0,3,2,0,1,1,1,0,1,0,0] 15 7 s297 = true := by decide
private def s298 : RefuteTree := rB [rT 4 11,rS 277,rB [rO 6 [(0,cE 11),(2,cE 9)],rR 2 (c0 9 [(1,c0 14 [(0,cE 15)])]),rO 6 [(0,cE 11),(2,cE 9)],rR 2 (c0 9 [(1,c0 14 [(0,cE 15)])]),rR 2 (c0 9 [(1,c0 14 [(0,cE 15)])]),rR 2 (c0 9 [(1,c0 14 [(0,cE 15)])]),rR 2 (c0 9 [(1,c0 14 [(0,cE 15)])])],rS 278,rS 279,rS 280,rS 276]
private theorem h298 : checkRefute (okPrefix 298) [2,5,4,0,3,2,0,1,1,1,0,1,0,0] 14 6 s298 = true := by decide
private def s299 : RefuteTree := rB [rT 4 11,rS 293,rS 294,rS 295,rS 296,rS 297,rB [rO 6 [(0,cE 11),(2,cE 9)],rR 6 (c0 14 [(0,cE 15)]),rR 6 (c0 14 [(0,cE 15)]),rR 6 (c0 14 [(0,cE 15)]),rR 6 (c0 14 [(0,cE 15)]),rR 6 (c0 14 [(0,cE 15)]),rO 6 [(0,cE 11),(2,cE 9)],rR 6 (c0 14 [(0,cE 15)])],rS 292]
private theorem h299 : checkRefute (okPrefix 299) [6,5,4,0,3,2,0,1,1,1,0,1,0,0] 14 7 s299 = true := by decide
private def s300 : RefuteTree := rB [rT 4 11,rS 288,rS 289,rS 290,rS 291,rB [rO 6 [(0,cE 11),(2,cE 9)],rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rO 6 [(0,cE 11),(2,cE 9)],rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)])],rS 287]
private theorem h300 : checkRefute (okPrefix 300) [4,5,4,0,3,2,0,1,1,1,0,1,0,0] 14 6 s300 = true := by decide
private def s301 : RefuteTree := rB [rT 4 11,rR 5 (c0 13 [(0,cE 14)]),rR 5 (c0 13 [(0,cE 14)]),rR 5 (c0 13 [(0,cE 14)]),rR 5 (c0 13 [(0,cE 14)]),rO 7 [(3,cE 10),(5,c0 13 [(0,cE 14)])],rR 5 (c0 13 [(0,cE 14)])]
private theorem h301 : checkRefute (okPrefix 301) [5,5,4,0,3,2,0,1,1,1,0,1,0,0] 14 6 s301 = true := by decide
private def s302 : RefuteTree := rB [rB [rT 4 11,rS 231,rS 232,rS 233,rS 234,rS 230],rB [rT 4 11,rS 236,rS 237,rS 238,rS 239,rS 235],rB [rT 4 11,rS 241,rB [rR 3 (c0 10 [(1,cE 13)]),rR 2 (c0 9 [(1,c0 14 [(0,cE 15)])]),rR 3 (c0 10 [(1,cE 13)]),rR 2 (c0 9 [(1,c0 14 [(0,cE 15)])]),rR 2 (c0 9 [(1,c0 14 [(0,cE 15)])]),rR 2 (c0 9 [(1,c0 14 [(0,cE 15)])])],rS 242,rS 243,rS 240],rB [rT 4 11,rS 245,rS 246,rS 247,rS 248,rS 244],rS 257,rS 258]
private theorem h302 : checkRefute (okPrefix 302) [3,4,0,3,2,0,1,1,1,0,1,0,0] 13 5 s302 = true := by decide
private def s303 : RefuteTree := rB [rB [rT 4 11,rS 260,rS 261,rS 262,rS 263,rS 259],rR 4 (c0 12 [(0,cE 13)]),rR 4 (c0 12 [(0,cE 13)]),rR 4 (c0 12 [(0,cE 13)]),rO 6 [(2,cE 9),(4,c0 12 [(0,cE 13)])],rR 4 (c0 12 [(0,cE 13)])]
private theorem h303 : checkRefute (okPrefix 303) [4,4,0,3,2,0,1,1,1,0,1,0,0] 13 5 s303 = true := by decide
private def s304 : RefuteTree := rB [rT 2 11,rT 6 7,rB [rB [rT 4 11,rS 204,rS 205,rS 206,rS 207,rS 203],rB [rT 4 11,rS 209,rS 210,rS 211,rS 212,rS 208],rS 227,rB [rT 4 11,rS 214,rS 215,rS 216,rS 217,rS 213],rS 229,rS 228],rS 302,rS 303,rB [rB [rT 4 11,rS 265,rS 266,rS 267,rS 268,rS 269,rS 264],rB [rT 4 11,rS 271,rS 272,rS 273,rS 274,rS 275,rS 270],rS 298,rB [rT 4 11,rS 282,rS 283,rS 284,rS 285,rS 286,rS 281],rS 300,rS 301,rS 299]]
private theorem h304 : checkRefute (okPrefix 304) [4,0,3,2,0,1,1,1,0,1,0,0] 12 5 s304 = true := by decide
private def s305 : RefuteTree := rB [rT 2 11,rT 6 7,rS 173,rB [rB [rT 4 11,rS 151,rS 152,rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])],rB [rT 4 11,rS 153,rS 154,rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])],rS 157,rB [rT 4 11,rS 155,rO 1 [(2,c0 9 [(1,cE 12)])],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])],rS 158],rS 174]
private theorem h305 : checkRefute (okPrefix 305) [2,0,3,2,0,1,1,1,0,1,0,0] 12 4 s305 = true := by decide
private def s306 : RefuteTree := rB [rT 4 13,rT 3 14,rO 5 [(0,cE 8),(2,cE 11)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h306 : checkRefute (okPrefix 306) [0,1,1,0,2,2,3,2,0,1,1,1,0,1,0,0] 16 4 s306 = true := by decide
private def s307 : RefuteTree := rB [rS 306,rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h307 : checkRefute (okPrefix 307) [1,1,0,2,2,3,2,0,1,1,1,0,1,0,0] 15 4 s307 = true := by decide
private def s308 : RefuteTree := rB [rB [rT 4 13,rO 1 [(2,cE 9)],rO 5 [(0,cE 8),(2,cE 11)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]],rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rO 7 [(2,c0 12 [(0,cE 14)]),(3,cE 10)],rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])])]
private theorem h308 : checkRefute (okPrefix 308) [1,2,0,2,2,3,2,0,1,1,1,0,1,0,0] 15 4 s308 = true := by decide
private def s309 : RefuteTree := rB [rT 4 13,rO 1 [(2,cE 9)],rO 5 [(0,cE 8),(2,cE 11)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h309 : checkRefute (okPrefix 309) [0,1,3,0,2,2,3,2,0,1,1,1,0,1,0,0] 16 4 s309 = true := by decide
private def s310 : RefuteTree := rB [rS 309,rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h310 : checkRefute (okPrefix 310) [1,3,0,2,2,3,2,0,1,1,1,0,1,0,0] 15 4 s310 = true := by decide
private def s311 : RefuteTree := rB [rT 4 13,rO 1 [(2,cE 9)],rO 5 [(0,cE 8),(2,cE 11)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h311 : checkRefute (okPrefix 311) [0,1,4,0,2,2,3,2,0,1,1,1,0,1,0,0] 16 5 s311 = true := by decide
private def s312 : RefuteTree := rB [rS 311,rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h312 : checkRefute (okPrefix 312) [1,4,0,2,2,3,2,0,1,1,1,0,1,0,0] 15 5 s312 = true := by decide
private def s313 : RefuteTree := rB [rT 2 13,rS 312,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h313 : checkRefute (okPrefix 313) [4,0,2,2,3,2,0,1,1,1,0,1,0,0] 14 5 s313 = true := by decide
private def s314 : RefuteTree := rB [rT 1 16,rT 3 14,rO 5 [(0,cE 8),(2,cE 11)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h314 : checkRefute (okPrefix 314) [0,1,1,2,2,2,3,2,0,1,1,1,0,1,0,0] 16 4 s314 = true := by decide
private def s315 : RefuteTree := rB [rS 314,rO 8 [(2,c1 9 [(1,cE 12)])],rR 1 (c0 3 [(2,c0 14 [(0,cE 15)])]),rR 1 (c0 3 [(2,c0 14 [(0,cE 15)])]),rR 1 (c0 3 [(2,c0 14 [(0,cE 15)])])]
private theorem h315 : checkRefute (okPrefix 315) [1,1,2,2,2,3,2,0,1,1,1,0,1,0,0] 15 4 s315 = true := by decide
private def s316 : RefuteTree := rB [rT 1 13,rB [rT 2 13,rS 307,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])],rB [rT 2 13,rS 308,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])],rB [rT 2 13,rS 310,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])],rS 313]
private theorem h316 : checkRefute (okPrefix 316) [0,2,2,3,2,0,1,1,1,0,1,0,0] 13 4 s316 = true := by decide
private def s317 : RefuteTree := rB [rO 5 [(0,cE 8),(2,c0 11 [(0,cE 12)])],rB [rR 2 (c0 9 [(1,cE 12)]),rS 315,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])],rO 5 [(0,cE 8),(2,c0 11 [(0,cE 12)])],rO 5 [(0,cE 8),(2,c0 11 [(0,cE 12)])],rO 5 [(0,cE 8),(2,c0 11 [(0,cE 12)])]]
private theorem h317 : checkRefute (okPrefix 317) [2,2,2,3,2,0,1,1,1,0,1,0,0] 13 4 s317 = true := by decide
private def s318 : RefuteTree := rB [rO 5 [(0,cE 8),(2,cE 11)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h318 : checkRefute (okPrefix 318) [4,1,0,2,3,2,3,2,0,1,1,1,0,1,0,0] 16 5 s318 = true := by decide
private def s319 : RefuteTree := rB [rO 5 [(0,cE 8),(2,cE 11)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h319 : checkRefute (okPrefix 319) [1,1,0,2,3,2,3,2,0,1,1,1,0,1,0,0] 16 4 s319 = true := by decide
private def s320 : RefuteTree := rB [rT 2 14,rS 319,rB [rO 5 [(0,cE 8),(2,cE 11)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]],rB [rO 5 [(0,cE 8),(2,cE 11)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]],rS 318]
private theorem h320 : checkRefute (okPrefix 320) [1,0,2,3,2,3,2,0,1,1,1,0,1,0,0] 15 4 s320 = true := by decide
private def s321 : RefuteTree := rB [rB [rT 1 14,rS 320,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]],rR 3 (c0 10 [(0,cE 12)]),rR 3 (c0 10 [(0,cE 12)]),rO 5 [(0,cE 8),(3,c0 10 [(0,cE 12)])],rR 3 (c0 10 [(0,cE 12)])]
private theorem h321 : checkRefute (okPrefix 321) [2,3,2,3,2,0,1,1,1,0,1,0,0] 13 4 s321 = true := by decide
private def s322 : RefuteTree := rB [rO 6 [(2,c1 9 [(0,cE 11)])],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,c1 9 [(0,cE 11)])],rO 6 [(2,c1 9 [(0,cE 11)])],rO 6 [(2,c1 9 [(0,cE 11)])],rO 6 [(2,c1 9 [(0,cE 11)])]]
private theorem h322 : checkRefute (okPrefix 322) [1,1,0,4,2,3,2,0,1,1,1,0,1,0,0] 15 5 s322 = true := by decide
private def s323 : RefuteTree := rB [rO 6 [(2,c1 9 [(0,cE 11)])],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,c1 9 [(0,cE 11)])],rO 6 [(2,c1 9 [(0,cE 11)])],rO 6 [(2,c1 9 [(0,cE 11)])],rO 6 [(2,c1 9 [(0,cE 11)])]]
private theorem h323 : checkRefute (okPrefix 323) [1,2,0,4,2,3,2,0,1,1,1,0,1,0,0] 15 5 s323 = true := by decide
private def s324 : RefuteTree := rB [rO 6 [(2,c1 9 [(0,cE 11)])],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,c1 9 [(0,cE 11)])],rO 6 [(2,c1 9 [(0,cE 11)])],rO 6 [(2,c1 9 [(0,cE 11)])],rO 6 [(2,c1 9 [(0,cE 11)])]]
private theorem h324 : checkRefute (okPrefix 324) [1,3,0,4,2,3,2,0,1,1,1,0,1,0,0] 15 5 s324 = true := by decide
private def s325 : RefuteTree := rB [rO 6 [(2,c1 9 [(0,cE 11)])],rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rO 6 [(2,c1 9 [(0,cE 11)])],rR 4 (c0 12 [(0,cE 14)])]
private theorem h325 : checkRefute (okPrefix 325) [1,4,0,4,2,3,2,0,1,1,1,0,1,0,0] 15 5 s325 = true := by decide
private def s326 : RefuteTree := rB [rO 6 [(2,c1 9 [(0,cE 11)])],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,c1 9 [(0,cE 11)])],rO 6 [(2,c1 9 [(0,cE 11)])],rO 6 [(2,c1 9 [(0,cE 11)])],rO 6 [(2,c1 9 [(0,cE 11)])],rO 6 [(2,c1 9 [(0,cE 11)])]]
private theorem h326 : checkRefute (okPrefix 326) [1,5,0,4,2,3,2,0,1,1,1,0,1,0,0] 15 6 s326 = true := by decide
private def s327 : RefuteTree := rB [rT 2 13,rS 326,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h327 : checkRefute (okPrefix 327) [5,0,4,2,3,2,0,1,1,1,0,1,0,0] 14 6 s327 = true := by decide
private def s328 : RefuteTree := rB [rT 2 13,rS 322,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h328 : checkRefute (okPrefix 328) [1,0,4,2,3,2,0,1,1,1,0,1,0,0] 14 5 s328 = true := by decide
private def s329 : RefuteTree := rB [rT 2 13,rS 323,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h329 : checkRefute (okPrefix 329) [2,0,4,2,3,2,0,1,1,1,0,1,0,0] 14 5 s329 = true := by decide
private def s330 : RefuteTree := rB [rT 2 13,rS 324,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h330 : checkRefute (okPrefix 330) [3,0,4,2,3,2,0,1,1,1,0,1,0,0] 14 5 s330 = true := by decide
private def s331 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,cE 9),(3,cE 10)]]
private theorem h331 : checkRefute (okPrefix 331) [1,0,2,4,2,3,2,0,1,1,1,0,1,0,0] 15 5 s331 = true := by decide
private def s332 : RefuteTree := rB [rT 1 16,rT 3 14,rO 5 [(0,cE 8),(2,cE 11)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h332 : checkRefute (okPrefix 332) [0,1,1,2,4,2,3,2,0,1,1,1,0,1,0,0] 16 5 s332 = true := by decide
private def s333 : RefuteTree := rB [rS 332,rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,cE 9),(3,cE 10)]]
private theorem h333 : checkRefute (okPrefix 333) [1,1,2,4,2,3,2,0,1,1,1,0,1,0,0] 15 5 s333 = true := by decide
private def s334 : RefuteTree := rB [rT 1 16,rO 1 [(2,cE 9)],rO 5 [(0,cE 8),(2,cE 11)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h334 : checkRefute (okPrefix 334) [0,1,3,2,4,2,3,2,0,1,1,1,0,1,0,0] 16 5 s334 = true := by decide
private def s335 : RefuteTree := rB [rS 334,rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,cE 9),(3,cE 10)]]
private theorem h335 : checkRefute (okPrefix 335) [1,3,2,4,2,3,2,0,1,1,1,0,1,0,0] 15 5 s335 = true := by decide
private def s336 : RefuteTree := rB [rT 1 16,rO 1 [(2,cE 9)],rO 5 [(0,cE 8),(2,cE 11)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h336 : checkRefute (okPrefix 336) [0,1,4,2,4,2,3,2,0,1,1,1,0,1,0,0] 16 5 s336 = true := by decide
private def s337 : RefuteTree := rB [rS 336,rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rR 4 (c0 12 [(0,cE 14)]),rO 7 [(3,cE 10),(4,c0 12 [(0,cE 14)])],rR 4 (c0 12 [(0,cE 14)])]
private theorem h337 : checkRefute (okPrefix 337) [1,4,2,4,2,3,2,0,1,1,1,0,1,0,0] 15 5 s337 = true := by decide
private def s338 : RefuteTree := rB [rT 1 16,rO 1 [(2,cE 9)],rO 5 [(0,cE 8),(2,cE 11)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h338 : checkRefute (okPrefix 338) [0,1,5,2,4,2,3,2,0,1,1,1,0,1,0,0] 16 6 s338 = true := by decide
private def s339 : RefuteTree := rB [rS 338,rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,cE 9),(3,cE 10)]]
private theorem h339 : checkRefute (okPrefix 339) [1,5,2,4,2,3,2,0,1,1,1,0,1,0,0] 15 6 s339 = true := by decide
private def s340 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rO 7 [(2,c0 13 [(0,cE 14)]),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h340 : checkRefute (okPrefix 340) [2,2,4,2,3,2,0,1,1,1,0,1,0,0] 14 5 s340 = true := by decide
private def s341 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 339,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h341 : checkRefute (okPrefix 341) [5,2,4,2,3,2,0,1,1,1,0,1,0,0] 14 6 s341 = true := by decide
private def s342 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 333,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h342 : checkRefute (okPrefix 342) [1,2,4,2,3,2,0,1,1,1,0,1,0,0] 14 5 s342 = true := by decide
private def s343 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 335,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h343 : checkRefute (okPrefix 343) [3,2,4,2,3,2,0,1,1,1,0,1,0,0] 14 5 s343 = true := by decide
private def s344 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 337,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h344 : checkRefute (okPrefix 344) [4,2,4,2,3,2,0,1,1,1,0,1,0,0] 14 5 s344 = true := by decide
private def s345 : RefuteTree := rB [rT 1 13,rS 328,rS 329,rS 330,rB [rT 2 13,rS 325,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]],rS 327]
private theorem h345 : checkRefute (okPrefix 345) [0,4,2,3,2,0,1,1,1,0,1,0,0] 13 5 s345 = true := by decide
private def s346 : RefuteTree := rB [rS 345,rT 6 7,rB [rB [rT 1 14,rS 331,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]],rS 342,rS 340,rS 343,rS 344,rS 341],rR 2 (c0 9 [(0,cE 11)]),rR 2 (c0 9 [(0,cE 11)]),rR 2 (c0 9 [(0,cE 11)])]
private theorem h346 : checkRefute (okPrefix 346) [4,2,3,2,0,1,1,1,0,1,0,0] 12 5 s346 = true := by decide
private def s347 : RefuteTree := rB [rT 4 13,rT 3 14,rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h347 : checkRefute (okPrefix 347) [1,1,1,0,3,3,3,2,0,1,1,1,0,1,0,0] 16 4 s347 = true := by decide
private def s348 : RefuteTree := rB [rO 6 [(2,cE 9),(3,cE 11)],rS 347,rO 6 [(2,cE 9),(3,cE 11)],rO 6 [(2,cE 9),(3,cE 11)],rO 6 [(2,cE 9),(3,cE 11)]]
private theorem h348 : checkRefute (okPrefix 348) [1,1,0,3,3,3,2,0,1,1,1,0,1,0,0] 15 4 s348 = true := by decide
private def s349 : RefuteTree := rB [rT 4 13,rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h349 : checkRefute (okPrefix 349) [1,1,3,0,3,3,3,2,0,1,1,1,0,1,0,0] 16 4 s349 = true := by decide
private def s350 : RefuteTree := rB [rO 6 [(2,cE 9),(3,cE 11)],rS 349,rO 6 [(2,cE 9),(3,cE 11)],rO 6 [(2,cE 9),(3,cE 11)],rO 6 [(2,cE 9),(3,cE 11)]]
private theorem h350 : checkRefute (okPrefix 350) [1,3,0,3,3,3,2,0,1,1,1,0,1,0,0] 15 4 s350 = true := by decide
private def s351 : RefuteTree := rB [rT 2 13,rS 348,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h351 : checkRefute (okPrefix 351) [1,0,3,3,3,2,0,1,1,1,0,1,0,0] 14 4 s351 = true := by decide
private def s352 : RefuteTree := rB [rT 2 13,rS 350,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h352 : checkRefute (okPrefix 352) [3,0,3,3,3,2,0,1,1,1,0,1,0,0] 14 4 s352 = true := by decide
private def s353 : RefuteTree := rB [rT 2 14,rB [rB [rT 4 14,rT 3 15,rO 2 [(3,cE 10)],rR 2 (cE 9),rR 2 (cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(2,cE 9),(3,cE 11)],rR 3 (c0 10 [(1,cE 13)])]
private theorem h353 : checkRefute (okPrefix 353) [1,0,3,3,3,3,2,0,1,1,1,0,1,0,0] 15 4 s353 = true := by decide
private def s354 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rB [rB [rT 1 17,rT 3 15,rO 2 [(3,cE 10)],rR 2 (cE 9),rR 2 (cE 9)],rT 3 14,rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]],rR 1 (c0 3 [(3,c0 14 [(0,cE 15)])]),rR 1 (c0 3 [(3,c0 14 [(0,cE 15)])]),rR 1 (c0 3 [(3,c0 14 [(0,cE 15)])])]
private theorem h354 : checkRefute (okPrefix 354) [1,1,3,3,3,3,2,0,1,1,1,0,1,0,0] 15 4 s354 = true := by decide
private def s355 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rB [rB [rT 1 17,rT 3 15,rO 2 [(3,cE 10)],rR 2 (cE 9),rR 2 (cE 9)],rR 1 (c0 3 [(3,c0 15 [(0,cE 16)])]),rR 1 (c0 3 [(3,c0 15 [(0,cE 16)])]),rR 1 (c0 3 [(3,c0 15 [(0,cE 16)])]),rR 1 (c0 3 [(3,c0 15 [(0,cE 16)])])],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(2,cE 9),(3,cE 11)],rR 3 (c0 10 [(1,cE 13)])]
private theorem h355 : checkRefute (okPrefix 355) [1,2,3,3,3,3,2,0,1,1,1,0,1,0,0] 15 4 s355 = true := by decide
private def s356 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rB [rB [rT 1 17,rT 3 15,rR 3 (c0 10 [(0,c0 11 [(1,cE 14)])]),rR 2 (cE 9),rR 2 (cE 9)],rO 1 [(2,cE 9)],rR 1 (c0 3 [(3,c0 15 [(0,cE 16)])]),rR 1 (c0 3 [(3,c0 15 [(0,cE 16)])]),rR 1 (c0 3 [(3,c0 15 [(0,cE 16)])])],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(2,cE 9),(3,cE 11)],rR 3 (c0 10 [(1,cE 13)])]
private theorem h356 : checkRefute (okPrefix 356) [1,3,3,3,3,3,2,0,1,1,1,0,1,0,0] 15 4 s356 = true := by decide
private def s357 : RefuteTree := rB [rB [rT 1 17,rT 3 15,rO 2 [(3,cE 10)],rR 2 (cE 9),rR 2 (cE 9),rR 2 (cE 9)],rR 1 (c0 3 [(3,c0 15 [(0,cE 16)])]),rR 1 (c0 3 [(3,c0 15 [(0,cE 16)])]),rR 1 (c0 3 [(3,c0 15 [(0,cE 16)])]),rR 1 (c0 3 [(3,c0 15 [(0,cE 16)])]),rR 1 (c0 3 [(3,c0 15 [(0,cE 16)])])]
private theorem h357 : checkRefute (okPrefix 357) [1,1,4,3,3,3,3,2,0,1,1,1,0,1,0,0] 16 5 s357 = true := by decide
private def s358 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rS 357,rR 3 (c0 10 [(1,cE 13)]),rO 6 [(2,cE 9),(3,cE 11)],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h358 : checkRefute (okPrefix 358) [1,4,3,3,3,3,2,0,1,1,1,0,1,0,0] 15 5 s358 = true := by decide
private def s359 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 358,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h359 : checkRefute (okPrefix 359) [4,3,3,3,3,2,0,1,1,1,0,1,0,0] 14 5 s359 = true := by decide
private def s360 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 354,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h360 : checkRefute (okPrefix 360) [1,3,3,3,3,2,0,1,1,1,0,1,0,0] 14 4 s360 = true := by decide
private def s361 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 355,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h361 : checkRefute (okPrefix 361) [2,3,3,3,3,2,0,1,1,1,0,1,0,0] 14 4 s361 = true := by decide
private def s362 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 356,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h362 : checkRefute (okPrefix 362) [3,3,3,3,3,2,0,1,1,1,0,1,0,0] 14 4 s362 = true := by decide
private def s363 : RefuteTree := rB [rT 1 13,rS 351,rO 7 [(3,c1 10 [(0,cE 12)])],rS 352,rO 7 [(3,c1 10 [(0,cE 12)])]]
private theorem h363 : checkRefute (okPrefix 363) [0,3,3,3,2,0,1,1,1,0,1,0,0] 13 4 s363 = true := by decide
private def s364 : RefuteTree := rB [rB [rT 1 14,rS 353,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]],rS 360,rS 361,rS 362,rS 359]
private theorem h364 : checkRefute (okPrefix 364) [3,3,3,3,2,0,1,1,1,0,1,0,0] 13 4 s364 = true := by decide
private def s365 : RefuteTree := rB [rT 4 13,rT 3 14,rO 5 [(0,cE 8),(4,cE 11)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h365 : checkRefute (okPrefix 365) [0,1,1,0,2,4,3,2,0,1,1,1,0,1,0,0] 16 5 s365 = true := by decide
private def s366 : RefuteTree := rB [rS 365,rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h366 : checkRefute (okPrefix 366) [1,1,0,2,4,3,2,0,1,1,1,0,1,0,0] 15 5 s366 = true := by decide
private def s367 : RefuteTree := rB [rT 4 13,rO 1 [(2,cE 9)],rO 5 [(0,cE 8),(4,cE 11)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h367 : checkRefute (okPrefix 367) [0,1,2,0,2,4,3,2,0,1,1,1,0,1,0,0] 16 5 s367 = true := by decide
private def s368 : RefuteTree := rB [rS 367,rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rO 7 [(2,c0 12 [(0,cE 14)]),(3,cE 10)],rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])])]
private theorem h368 : checkRefute (okPrefix 368) [1,2,0,2,4,3,2,0,1,1,1,0,1,0,0] 15 5 s368 = true := by decide
private def s369 : RefuteTree := rB [rT 4 13,rO 1 [(2,cE 9)],rO 5 [(0,cE 8),(4,cE 11)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h369 : checkRefute (okPrefix 369) [0,1,3,0,2,4,3,2,0,1,1,1,0,1,0,0] 16 5 s369 = true := by decide
private def s370 : RefuteTree := rB [rS 369,rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h370 : checkRefute (okPrefix 370) [1,3,0,2,4,3,2,0,1,1,1,0,1,0,0] 15 5 s370 = true := by decide
private def s371 : RefuteTree := rB [rT 4 13,rO 1 [(2,cE 9)],rR 4 (c0 11 [(1,cE 14)]),rR 4 (c0 11 [(1,cE 14)]),rO 1 [(2,cE 9)],rR 4 (c0 11 [(1,cE 14)])]
private theorem h371 : checkRefute (okPrefix 371) [0,1,4,0,2,4,3,2,0,1,1,1,0,1,0,0] 16 5 s371 = true := by decide
private def s372 : RefuteTree := rB [rS 371,rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h372 : checkRefute (okPrefix 372) [1,4,0,2,4,3,2,0,1,1,1,0,1,0,0] 15 5 s372 = true := by decide
private def s373 : RefuteTree := rB [rT 4 13,rO 1 [(2,cE 9)],rO 5 [(0,cE 8),(4,cE 11)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h373 : checkRefute (okPrefix 373) [0,1,5,0,2,4,3,2,0,1,1,1,0,1,0,0] 16 6 s373 = true := by decide
private def s374 : RefuteTree := rB [rS 373,rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h374 : checkRefute (okPrefix 374) [1,5,0,2,4,3,2,0,1,1,1,0,1,0,0] 15 6 s374 = true := by decide
private def s375 : RefuteTree := rB [rT 2 13,rS 374,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h375 : checkRefute (okPrefix 375) [5,0,2,4,3,2,0,1,1,1,0,1,0,0] 14 6 s375 = true := by decide
private def s376 : RefuteTree := rB [rT 2 13,rS 366,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h376 : checkRefute (okPrefix 376) [1,0,2,4,3,2,0,1,1,1,0,1,0,0] 14 5 s376 = true := by decide
private def s377 : RefuteTree := rB [rT 2 13,rS 368,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h377 : checkRefute (okPrefix 377) [2,0,2,4,3,2,0,1,1,1,0,1,0,0] 14 5 s377 = true := by decide
private def s378 : RefuteTree := rB [rT 2 14,rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h378 : checkRefute (okPrefix 378) [1,0,2,2,4,3,2,0,1,1,1,0,1,0,0] 15 5 s378 = true := by decide
private def s379 : RefuteTree := rB [rT 1 16,rT 3 14,rO 5 [(0,cE 8),(4,cE 11)],rR 2 (c0 9 [(0,cE 13)]),rR 2 (c0 9 [(0,cE 13)]),rR 2 (c0 9 [(0,cE 13)])]
private theorem h379 : checkRefute (okPrefix 379) [0,1,1,2,2,4,3,2,0,1,1,1,0,1,0,0] 16 5 s379 = true := by decide
private def s380 : RefuteTree := rB [rS 379,rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h380 : checkRefute (okPrefix 380) [1,1,2,2,4,3,2,0,1,1,1,0,1,0,0] 15 5 s380 = true := by decide
private def s381 : RefuteTree := rB [rT 1 16,rR 2 (c0 9 [(0,cE 13)]),rO 5 [(0,cE 8),(4,cE 11)],rR 2 (c0 9 [(0,cE 13)]),rR 2 (c0 9 [(0,cE 13)]),rR 2 (c0 9 [(0,cE 13)])]
private theorem h381 : checkRefute (okPrefix 381) [0,1,2,2,2,4,3,2,0,1,1,1,0,1,0,0] 16 5 s381 = true := by decide
private def s382 : RefuteTree := rB [rS 381,rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rO 8 [(2,cE 9),(3,cE 10)],rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])])]
private theorem h382 : checkRefute (okPrefix 382) [1,2,2,2,4,3,2,0,1,1,1,0,1,0,0] 15 5 s382 = true := by decide
private def s383 : RefuteTree := rB [rR 2 (c0 9 [(1,cE 12)]),rS 380,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h383 : checkRefute (okPrefix 383) [1,2,2,4,3,2,0,1,1,1,0,1,0,0] 14 5 s383 = true := by decide
private def s384 : RefuteTree := rB [rR 2 (c0 9 [(1,cE 12)]),rS 382,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h384 : checkRefute (okPrefix 384) [2,2,2,4,3,2,0,1,1,1,0,1,0,0] 14 5 s384 = true := by decide
private def s385 : RefuteTree := rB [rT 1 14,rS 378,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h385 : checkRefute (okPrefix 385) [0,2,2,4,3,2,0,1,1,1,0,1,0,0] 14 5 s385 = true := by decide
private def s386 : RefuteTree := rB [rT 2 14,rO 8 [(2,c1 9 [(1,cE 12)])],rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,c1 9 [(1,cE 12)])],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h386 : checkRefute (okPrefix 386) [1,0,3,2,4,3,2,0,1,1,1,0,1,0,0] 15 5 s386 = true := by decide
private def s387 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,c1 9 [(1,cE 12)])],rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,c1 9 [(1,cE 12)])],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h387 : checkRefute (okPrefix 387) [1,1,3,2,4,3,2,0,1,1,1,0,1,0,0] 15 5 s387 = true := by decide
private def s388 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,c1 9 [(1,cE 12)])],rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,c1 9 [(1,cE 12)])],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h388 : checkRefute (okPrefix 388) [1,3,3,2,4,3,2,0,1,1,1,0,1,0,0] 15 5 s388 = true := by decide
private def s389 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,c1 9 [(1,cE 12)])],rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,c1 9 [(1,cE 12)])],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h389 : checkRefute (okPrefix 389) [1,4,3,2,4,3,2,0,1,1,1,0,1,0,0] 15 5 s389 = true := by decide
private def s390 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,c1 9 [(1,cE 12)])],rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,c1 9 [(1,cE 12)])],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h390 : checkRefute (okPrefix 390) [1,5,3,2,4,3,2,0,1,1,1,0,1,0,0] 15 6 s390 = true := by decide
private def s391 : RefuteTree := rB [rR 2 (c0 9 [(1,cE 12)]),rB [rR 3 (c0 10 [(1,cE 13)]),rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rR 3 (c0 10 [(1,cE 13)]),rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])])],rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h391 : checkRefute (okPrefix 391) [2,3,2,4,3,2,0,1,1,1,0,1,0,0] 14 5 s391 = true := by decide
private def s392 : RefuteTree := rB [rR 2 (c0 9 [(1,cE 12)]),rS 390,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h392 : checkRefute (okPrefix 392) [5,3,2,4,3,2,0,1,1,1,0,1,0,0] 14 6 s392 = true := by decide
private def s393 : RefuteTree := rB [rR 2 (c0 9 [(1,cE 12)]),rS 387,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h393 : checkRefute (okPrefix 393) [1,3,2,4,3,2,0,1,1,1,0,1,0,0] 14 5 s393 = true := by decide
private def s394 : RefuteTree := rB [rR 2 (c0 9 [(1,cE 12)]),rS 388,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h394 : checkRefute (okPrefix 394) [3,3,2,4,3,2,0,1,1,1,0,1,0,0] 14 5 s394 = true := by decide
private def s395 : RefuteTree := rB [rR 2 (c0 9 [(1,cE 12)]),rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h395 : checkRefute (okPrefix 395) [5,4,2,4,3,2,0,1,1,1,0,1,0,0] 14 6 s395 = true := by decide
private def s396 : RefuteTree := rB [rR 2 (c0 9 [(1,cE 12)]),rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h396 : checkRefute (okPrefix 396) [1,4,2,4,3,2,0,1,1,1,0,1,0,0] 14 5 s396 = true := by decide
private def s397 : RefuteTree := rB [rR 2 (c0 9 [(1,cE 12)]),rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h397 : checkRefute (okPrefix 397) [2,4,2,4,3,2,0,1,1,1,0,1,0,0] 14 5 s397 = true := by decide
private def s398 : RefuteTree := rB [rR 2 (c0 9 [(1,cE 12)]),rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h398 : checkRefute (okPrefix 398) [3,4,2,4,3,2,0,1,1,1,0,1,0,0] 14 5 s398 = true := by decide
private def s399 : RefuteTree := rB [rT 2 14,rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h399 : checkRefute (okPrefix 399) [1,0,5,2,4,3,2,0,1,1,1,0,1,0,0] 15 6 s399 = true := by decide
private def s400 : RefuteTree := rB [rT 1 16,rT 3 14,rO 5 [(0,cE 8),(4,cE 11)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h400 : checkRefute (okPrefix 400) [0,1,1,5,2,4,3,2,0,1,1,1,0,1,0,0] 16 6 s400 = true := by decide
private def s401 : RefuteTree := rB [rS 400,rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h401 : checkRefute (okPrefix 401) [1,1,5,2,4,3,2,0,1,1,1,0,1,0,0] 15 6 s401 = true := by decide
private def s402 : RefuteTree := rB [rT 1 16,rO 1 [(2,cE 9)],rO 5 [(0,cE 8),(4,cE 11)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h402 : checkRefute (okPrefix 402) [0,1,2,5,2,4,3,2,0,1,1,1,0,1,0,0] 16 6 s402 = true := by decide
private def s403 : RefuteTree := rB [rS 402,rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rO 7 [(2,c0 12 [(0,cE 14)]),(3,cE 10)],rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])]),rR 2 (c0 9 [(1,c0 12 [(0,cE 14)])])]
private theorem h403 : checkRefute (okPrefix 403) [1,2,5,2,4,3,2,0,1,1,1,0,1,0,0] 15 6 s403 = true := by decide
private def s404 : RefuteTree := rB [rT 1 16,rO 1 [(2,cE 9)],rO 5 [(0,cE 8),(4,cE 11)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h404 : checkRefute (okPrefix 404) [0,1,3,5,2,4,3,2,0,1,1,1,0,1,0,0] 16 6 s404 = true := by decide
private def s405 : RefuteTree := rB [rS 404,rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h405 : checkRefute (okPrefix 405) [1,3,5,2,4,3,2,0,1,1,1,0,1,0,0] 15 6 s405 = true := by decide
private def s406 : RefuteTree := rB [rT 1 16,rO 1 [(2,cE 9)],rR 4 (c0 11 [(1,cE 14)]),rR 4 (c0 11 [(1,cE 14)]),rO 1 [(2,cE 9)],rR 4 (c0 11 [(1,cE 14)]),rR 4 (c0 11 [(1,cE 14)])]
private theorem h406 : checkRefute (okPrefix 406) [0,1,4,5,2,4,3,2,0,1,1,1,0,1,0,0] 16 6 s406 = true := by decide
private def s407 : RefuteTree := rB [rS 406,rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h407 : checkRefute (okPrefix 407) [1,4,5,2,4,3,2,0,1,1,1,0,1,0,0] 15 6 s407 = true := by decide
private def s408 : RefuteTree := rB [rT 1 16,rO 1 [(2,cE 9)],rO 5 [(0,cE 8),(4,cE 11)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h408 : checkRefute (okPrefix 408) [0,1,6,5,2,4,3,2,0,1,1,1,0,1,0,0] 16 7 s408 = true := by decide
private def s409 : RefuteTree := rB [rS 408,rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,cE 9),(3,cE 10)],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])],rO 8 [(2,c1 9 [(1,cE 12)])]]
private theorem h409 : checkRefute (okPrefix 409) [1,6,5,2,4,3,2,0,1,1,1,0,1,0,0] 15 7 s409 = true := by decide
private def s410 : RefuteTree := rB [rR 2 (c0 9 [(1,cE 12)]),rS 409,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h410 : checkRefute (okPrefix 410) [6,5,2,4,3,2,0,1,1,1,0,1,0,0] 14 7 s410 = true := by decide
private def s411 : RefuteTree := rB [rR 2 (c0 9 [(1,cE 12)]),rS 401,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h411 : checkRefute (okPrefix 411) [1,5,2,4,3,2,0,1,1,1,0,1,0,0] 14 6 s411 = true := by decide
private def s412 : RefuteTree := rB [rR 2 (c0 9 [(1,cE 12)]),rS 403,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h412 : checkRefute (okPrefix 412) [2,5,2,4,3,2,0,1,1,1,0,1,0,0] 14 6 s412 = true := by decide
private def s413 : RefuteTree := rB [rR 2 (c0 9 [(1,cE 12)]),rS 405,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h413 : checkRefute (okPrefix 413) [3,5,2,4,3,2,0,1,1,1,0,1,0,0] 14 6 s413 = true := by decide
private def s414 : RefuteTree := rB [rR 2 (c0 9 [(1,cE 12)]),rS 407,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h414 : checkRefute (okPrefix 414) [4,5,2,4,3,2,0,1,1,1,0,1,0,0] 14 6 s414 = true := by decide
private def s415 : RefuteTree := rB [rR 2 (c0 9 [(1,cE 12)]),rR 5 (c0 13 [(0,cE 14)]),rR 5 (c0 13 [(0,cE 14)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])]
private theorem h415 : checkRefute (okPrefix 415) [5,5,2,4,3,2,0,1,1,1,0,1,0,0] 14 6 s415 = true := by decide
private def s416 : RefuteTree := rB [rS 385,rS 383,rS 384,rO 7 [(2,c0 12 [(0,cE 13)]),(3,cE 10)],rO 7 [(2,c0 12 [(0,cE 13)]),(3,cE 10)],rO 7 [(2,c0 12 [(0,cE 13)]),(3,cE 10)]]
private theorem h416 : checkRefute (okPrefix 416) [2,2,4,3,2,0,1,1,1,0,1,0,0] 13 5 s416 = true := by decide
private def s417 : RefuteTree := rB [rB [rT 1 14,rS 386,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])],rS 393,rS 391,rS 394,rB [rR 2 (c0 9 [(1,cE 12)]),rS 389,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])],rS 392]
private theorem h417 : checkRefute (okPrefix 417) [3,2,4,3,2,0,1,1,1,0,1,0,0] 13 5 s417 = true := by decide
private def s418 : RefuteTree := rB [rB [rT 1 14,rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])],rS 396,rS 397,rS 398,rB [rR 2 (c0 9 [(1,cE 12)]),rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])],rS 395]
private theorem h418 : checkRefute (okPrefix 418) [4,2,4,3,2,0,1,1,1,0,1,0,0] 13 5 s418 = true := by decide
private def s419 : RefuteTree := rB [rT 1 13,rS 376,rS 377,rB [rT 2 13,rS 370,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])],rB [rT 2 13,rS 372,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])],rS 375]
private theorem h419 : checkRefute (okPrefix 419) [0,2,4,3,2,0,1,1,1,0,1,0,0] 13 5 s419 = true := by decide
private def s420 : RefuteTree := rB [rO 5 [(0,cE 8),(4,cE 11)],rR 2 (c0 9 [(0,cE 13)]),rO 1 [(2,cE 9)],rR 2 (c0 9 [(0,cE 13)]),rR 2 (c0 9 [(0,cE 13)]),rR 2 (c0 9 [(0,cE 13)])]
private theorem h420 : checkRefute (okPrefix 420) [1,1,0,2,3,4,3,2,0,1,1,1,0,1,0,0] 16 5 s420 = true := by decide
private def s421 : RefuteTree := rB [rT 2 14,rS 420,rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h421 : checkRefute (okPrefix 421) [1,0,2,3,4,3,2,0,1,1,1,0,1,0,0] 15 5 s421 = true := by decide
private def s422 : RefuteTree := rB [rT 1 14,rS 421,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h422 : checkRefute (okPrefix 422) [0,2,3,4,3,2,0,1,1,1,0,1,0,0] 14 5 s422 = true := by decide
private def s423 : RefuteTree := rB [rT 2 14,rB [rO 5 [(0,cE 8),(4,cE 11)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(2,cE 9),(4,cE 11)],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h423 : checkRefute (okPrefix 423) [1,0,3,3,4,3,2,0,1,1,1,0,1,0,0] 15 5 s423 = true := by decide
private def s424 : RefuteTree := rB [rT 1 14,rS 423,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h424 : checkRefute (okPrefix 424) [0,3,3,4,3,2,0,1,1,1,0,1,0,0] 14 5 s424 = true := by decide
private def s425 : RefuteTree := rB [rO 5 [(0,cE 8),(4,cE 11)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)],rO 1 [(2,cE 9)]]
private theorem h425 : checkRefute (okPrefix 425) [1,1,0,5,3,4,3,2,0,1,1,1,0,1,0,0] 16 6 s425 = true := by decide
private def s426 : RefuteTree := rB [rT 2 14,rS 425,rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h426 : checkRefute (okPrefix 426) [1,0,5,3,4,3,2,0,1,1,1,0,1,0,0] 15 6 s426 = true := by decide
private def s427 : RefuteTree := rB [rT 1 14,rS 426,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h427 : checkRefute (okPrefix 427) [0,5,3,4,3,2,0,1,1,1,0,1,0,0] 14 6 s427 = true := by decide
private def s428 : RefuteTree := rB [rB [rT 1 14,rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)]),rO 5 [(0,cE 8),(3,cE 10)],rR 4 (c0 11 [(0,cE 13)])],rR 3 (c0 10 [(0,cE 12)]),rR 3 (c0 10 [(0,cE 12)]),rO 5 [(0,cE 8),(3,c0 10 [(0,cE 12)])],rR 3 (c0 10 [(0,cE 12)]),rR 3 (c0 10 [(0,cE 12)])]
private theorem h428 : checkRefute (okPrefix 428) [4,3,4,3,2,0,1,1,1,0,1,0,0] 13 5 s428 = true := by decide
private def s429 : RefuteTree := rB [rS 427,rR 3 (c0 10 [(0,cE 12)]),rR 3 (c0 10 [(0,cE 12)]),rO 5 [(0,cE 8),(3,c0 10 [(0,cE 12)])],rR 3 (c0 10 [(0,cE 12)]),rR 3 (c0 10 [(0,cE 12)]),rR 3 (c0 10 [(0,cE 12)])]
private theorem h429 : checkRefute (okPrefix 429) [5,3,4,3,2,0,1,1,1,0,1,0,0] 13 6 s429 = true := by decide
private def s430 : RefuteTree := rB [rT 1 13,rR 3 (c0 10 [(0,cE 12)]),rR 3 (c0 10 [(0,cE 12)]),rO 5 [(0,cE 8),(3,c0 10 [(0,cE 12)])],rR 3 (c0 10 [(0,cE 12)]),rR 3 (c0 10 [(0,cE 12)])]
private theorem h430 : checkRefute (okPrefix 430) [0,3,4,3,2,0,1,1,1,0,1,0,0] 13 5 s430 = true := by decide
private def s431 : RefuteTree := rB [rO 6 [(2,cE 9),(4,cE 11)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h431 : checkRefute (okPrefix 431) [1,1,0,4,4,3,2,0,1,1,1,0,1,0,0] 15 5 s431 = true := by decide
private def s432 : RefuteTree := rB [rO 6 [(2,cE 9),(4,cE 11)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h432 : checkRefute (okPrefix 432) [1,2,0,4,4,3,2,0,1,1,1,0,1,0,0] 15 5 s432 = true := by decide
private def s433 : RefuteTree := rB [rO 6 [(2,cE 9),(4,cE 11)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h433 : checkRefute (okPrefix 433) [1,3,0,4,4,3,2,0,1,1,1,0,1,0,0] 15 5 s433 = true := by decide
private def s434 : RefuteTree := rB [rO 6 [(2,cE 9),(4,cE 11)],rO 7 [(3,cE 10),(4,c0 12 [(0,cE 14)])],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h434 : checkRefute (okPrefix 434) [1,4,0,4,4,3,2,0,1,1,1,0,1,0,0] 15 5 s434 = true := by decide
private def s435 : RefuteTree := rB [rO 6 [(2,cE 9),(4,cE 11)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h435 : checkRefute (okPrefix 435) [1,5,0,4,4,3,2,0,1,1,1,0,1,0,0] 15 6 s435 = true := by decide
private def s436 : RefuteTree := rB [rT 2 13,rS 435,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h436 : checkRefute (okPrefix 436) [5,0,4,4,3,2,0,1,1,1,0,1,0,0] 14 6 s436 = true := by decide
private def s437 : RefuteTree := rB [rT 2 13,rS 431,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h437 : checkRefute (okPrefix 437) [1,0,4,4,3,2,0,1,1,1,0,1,0,0] 14 5 s437 = true := by decide
private def s438 : RefuteTree := rB [rT 2 13,rS 432,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h438 : checkRefute (okPrefix 438) [2,0,4,4,3,2,0,1,1,1,0,1,0,0] 14 5 s438 = true := by decide
private def s439 : RefuteTree := rB [rT 2 13,rS 433,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h439 : checkRefute (okPrefix 439) [3,0,4,4,3,2,0,1,1,1,0,1,0,0] 14 5 s439 = true := by decide
private def s440 : RefuteTree := rB [rO 6 [(2,cE 9),(4,cE 11)],rO 8 [(2,cE 9),(3,cE 10)],rR 1 (c0 3 [(4,c0 14 [(0,cE 15)])]),rR 1 (c0 3 [(4,c0 14 [(0,cE 15)])]),rR 1 (c0 3 [(4,c0 14 [(0,cE 15)])]),rR 1 (c0 3 [(4,c0 14 [(0,cE 15)])])]
private theorem h440 : checkRefute (okPrefix 440) [1,1,4,4,4,3,2,0,1,1,1,0,1,0,0] 15 5 s440 = true := by decide
private def s441 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 440,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h441 : checkRefute (okPrefix 441) [1,4,4,4,3,2,0,1,1,1,0,1,0,0] 14 5 s441 = true := by decide
private def s442 : RefuteTree := rB [rO 5 [(0,cE 8),(4,c0 11 [(0,cE 12)])],rS 441,rO 5 [(0,cE 8),(4,c0 11 [(0,cE 12)])],rO 5 [(0,cE 8),(4,c0 11 [(0,cE 12)])],rO 5 [(0,cE 8),(4,c0 11 [(0,cE 12)])],rO 5 [(0,cE 8),(4,c0 11 [(0,cE 12)])]]
private theorem h442 : checkRefute (okPrefix 442) [4,4,4,3,2,0,1,1,1,0,1,0,0] 13 5 s442 = true := by decide
private def s443 : RefuteTree := rB [rO 6 [(2,cE 9),(4,cE 11)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h443 : checkRefute (okPrefix 443) [1,1,0,5,4,3,2,0,1,1,1,0,1,0,0] 15 6 s443 = true := by decide
private def s444 : RefuteTree := rB [rO 6 [(2,cE 9),(4,cE 11)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h444 : checkRefute (okPrefix 444) [1,2,0,5,4,3,2,0,1,1,1,0,1,0,0] 15 6 s444 = true := by decide
private def s445 : RefuteTree := rB [rO 6 [(2,cE 9),(4,cE 11)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h445 : checkRefute (okPrefix 445) [1,3,0,5,4,3,2,0,1,1,1,0,1,0,0] 15 6 s445 = true := by decide
private def s446 : RefuteTree := rB [rO 6 [(2,cE 9),(4,cE 11)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h446 : checkRefute (okPrefix 446) [1,4,0,5,4,3,2,0,1,1,1,0,1,0,0] 15 6 s446 = true := by decide
private def s447 : RefuteTree := rB [rO 6 [(2,cE 9),(4,cE 11)],rR 5 (c0 12 [(0,cE 14)]),rR 5 (c0 12 [(0,cE 14)]),rR 5 (c0 12 [(0,cE 14)]),rR 5 (c0 12 [(0,cE 14)]),rO 6 [(2,cE 9),(4,cE 11)],rR 5 (c0 12 [(0,cE 14)])]
private theorem h447 : checkRefute (okPrefix 447) [1,5,0,5,4,3,2,0,1,1,1,0,1,0,0] 15 6 s447 = true := by decide
private def s448 : RefuteTree := rB [rO 6 [(2,cE 9),(4,cE 11)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h448 : checkRefute (okPrefix 448) [1,6,0,5,4,3,2,0,1,1,1,0,1,0,0] 15 7 s448 = true := by decide
private def s449 : RefuteTree := rB [rT 2 13,rS 448,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h449 : checkRefute (okPrefix 449) [6,0,5,4,3,2,0,1,1,1,0,1,0,0] 14 7 s449 = true := by decide
private def s450 : RefuteTree := rB [rT 2 13,rS 443,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h450 : checkRefute (okPrefix 450) [1,0,5,4,3,2,0,1,1,1,0,1,0,0] 14 6 s450 = true := by decide
private def s451 : RefuteTree := rB [rT 2 13,rS 444,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h451 : checkRefute (okPrefix 451) [2,0,5,4,3,2,0,1,1,1,0,1,0,0] 14 6 s451 = true := by decide
private def s452 : RefuteTree := rB [rT 2 13,rS 445,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h452 : checkRefute (okPrefix 452) [3,0,5,4,3,2,0,1,1,1,0,1,0,0] 14 6 s452 = true := by decide
private def s453 : RefuteTree := rB [rT 2 13,rS 446,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h453 : checkRefute (okPrefix 453) [4,0,5,4,3,2,0,1,1,1,0,1,0,0] 14 6 s453 = true := by decide
private def s454 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h454 : checkRefute (okPrefix 454) [1,0,2,5,4,3,2,0,1,1,1,0,1,0,0] 15 6 s454 = true := by decide
private def s455 : RefuteTree := rB [rO 6 [(2,cE 9),(4,cE 11)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h455 : checkRefute (okPrefix 455) [1,1,2,5,4,3,2,0,1,1,1,0,1,0,0] 15 6 s455 = true := by decide
private def s456 : RefuteTree := rB [rO 6 [(2,cE 9),(4,cE 11)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h456 : checkRefute (okPrefix 456) [1,3,2,5,4,3,2,0,1,1,1,0,1,0,0] 15 6 s456 = true := by decide
private def s457 : RefuteTree := rB [rO 6 [(2,cE 9),(4,cE 11)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h457 : checkRefute (okPrefix 457) [1,4,2,5,4,3,2,0,1,1,1,0,1,0,0] 15 6 s457 = true := by decide
private def s458 : RefuteTree := rB [rO 6 [(2,cE 9),(4,cE 11)],rR 5 (c0 12 [(0,cE 14)]),rR 5 (c0 12 [(0,cE 14)]),rR 5 (c0 12 [(0,cE 14)]),rR 5 (c0 12 [(0,cE 14)]),rO 6 [(2,cE 9),(4,cE 11)],rR 5 (c0 12 [(0,cE 14)])]
private theorem h458 : checkRefute (okPrefix 458) [1,5,2,5,4,3,2,0,1,1,1,0,1,0,0] 15 6 s458 = true := by decide
private def s459 : RefuteTree := rB [rO 6 [(2,cE 9),(4,cE 11)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h459 : checkRefute (okPrefix 459) [1,6,2,5,4,3,2,0,1,1,1,0,1,0,0] 15 7 s459 = true := by decide
private def s460 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rO 7 [(2,c0 13 [(0,cE 14)]),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h460 : checkRefute (okPrefix 460) [2,2,5,4,3,2,0,1,1,1,0,1,0,0] 14 6 s460 = true := by decide
private def s461 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 459,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h461 : checkRefute (okPrefix 461) [6,2,5,4,3,2,0,1,1,1,0,1,0,0] 14 7 s461 = true := by decide
private def s462 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 455,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h462 : checkRefute (okPrefix 462) [1,2,5,4,3,2,0,1,1,1,0,1,0,0] 14 6 s462 = true := by decide
private def s463 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 456,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h463 : checkRefute (okPrefix 463) [3,2,5,4,3,2,0,1,1,1,0,1,0,0] 14 6 s463 = true := by decide
private def s464 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 457,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h464 : checkRefute (okPrefix 464) [4,2,5,4,3,2,0,1,1,1,0,1,0,0] 14 6 s464 = true := by decide
private def s465 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 458,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h465 : checkRefute (okPrefix 465) [5,2,5,4,3,2,0,1,1,1,0,1,0,0] 14 6 s465 = true := by decide
private def s466 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(2,cE 9),(4,cE 11)],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h466 : checkRefute (okPrefix 466) [1,0,3,5,4,3,2,0,1,1,1,0,1,0,0] 15 6 s466 = true := by decide
private def s467 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(2,cE 9),(4,cE 11)],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h467 : checkRefute (okPrefix 467) [1,1,3,5,4,3,2,0,1,1,1,0,1,0,0] 15 6 s467 = true := by decide
private def s468 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(2,cE 9),(4,cE 11)],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h468 : checkRefute (okPrefix 468) [1,2,3,5,4,3,2,0,1,1,1,0,1,0,0] 15 6 s468 = true := by decide
private def s469 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(2,cE 9),(4,cE 11)],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h469 : checkRefute (okPrefix 469) [1,3,3,5,4,3,2,0,1,1,1,0,1,0,0] 15 6 s469 = true := by decide
private def s470 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(2,cE 9),(4,cE 11)],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h470 : checkRefute (okPrefix 470) [1,4,3,5,4,3,2,0,1,1,1,0,1,0,0] 15 6 s470 = true := by decide
private def s471 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rR 5 (c0 12 [(0,cE 14)]),rR 3 (c0 10 [(1,cE 13)]),rR 5 (c0 12 [(0,cE 14)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h471 : checkRefute (okPrefix 471) [1,5,3,5,4,3,2,0,1,1,1,0,1,0,0] 15 6 s471 = true := by decide
private def s472 : RefuteTree := rB [rR 3 (c0 10 [(1,cE 13)]),rO 8 [(2,cE 9),(3,cE 10)],rR 3 (c0 10 [(1,cE 13)]),rO 6 [(2,cE 9),(4,cE 11)],rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)]),rR 3 (c0 10 [(1,cE 13)])]
private theorem h472 : checkRefute (okPrefix 472) [1,6,3,5,4,3,2,0,1,1,1,0,1,0,0] 15 7 s472 = true := by decide
private def s473 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 472,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h473 : checkRefute (okPrefix 473) [6,3,5,4,3,2,0,1,1,1,0,1,0,0] 14 7 s473 = true := by decide
private def s474 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 467,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h474 : checkRefute (okPrefix 474) [1,3,5,4,3,2,0,1,1,1,0,1,0,0] 14 6 s474 = true := by decide
private def s475 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 468,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h475 : checkRefute (okPrefix 475) [2,3,5,4,3,2,0,1,1,1,0,1,0,0] 14 6 s475 = true := by decide
private def s476 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 469,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h476 : checkRefute (okPrefix 476) [3,3,5,4,3,2,0,1,1,1,0,1,0,0] 14 6 s476 = true := by decide
private def s477 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 470,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h477 : checkRefute (okPrefix 477) [4,3,5,4,3,2,0,1,1,1,0,1,0,0] 14 6 s477 = true := by decide
private def s478 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 471,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h478 : checkRefute (okPrefix 478) [5,3,5,4,3,2,0,1,1,1,0,1,0,0] 14 6 s478 = true := by decide
private def s479 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)]),rO 5 [(0,cE 8),(3,cE 10)],rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)])]
private theorem h479 : checkRefute (okPrefix 479) [6,4,5,4,3,2,0,1,1,1,0,1,0,0] 14 7 s479 = true := by decide
private def s480 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)]),rO 5 [(0,cE 8),(3,cE 10)],rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)])]
private theorem h480 : checkRefute (okPrefix 480) [1,4,5,4,3,2,0,1,1,1,0,1,0,0] 14 6 s480 = true := by decide
private def s481 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)]),rO 5 [(0,cE 8),(3,cE 10)],rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)])]
private theorem h481 : checkRefute (okPrefix 481) [2,4,5,4,3,2,0,1,1,1,0,1,0,0] 14 6 s481 = true := by decide
private def s482 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)]),rO 5 [(0,cE 8),(3,cE 10)],rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)])]
private theorem h482 : checkRefute (okPrefix 482) [3,4,5,4,3,2,0,1,1,1,0,1,0,0] 14 6 s482 = true := by decide
private def s483 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)]),rO 5 [(0,cE 8),(3,cE 10)],rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)])]
private theorem h483 : checkRefute (okPrefix 483) [4,4,5,4,3,2,0,1,1,1,0,1,0,0] 14 6 s483 = true := by decide
private def s484 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)]),rO 5 [(0,cE 8),(3,cE 10)],rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)])]
private theorem h484 : checkRefute (okPrefix 484) [5,4,5,4,3,2,0,1,1,1,0,1,0,0] 14 6 s484 = true := by decide
private def s485 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h485 : checkRefute (okPrefix 485) [1,0,5,5,4,3,2,0,1,1,1,0,1,0,0] 15 6 s485 = true := by decide
private def s486 : RefuteTree := rB [rT 1 14,rS 485,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h486 : checkRefute (okPrefix 486) [0,5,5,4,3,2,0,1,1,1,0,1,0,0] 14 6 s486 = true := by decide
private def s487 : RefuteTree := rB [rT 2 14,rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h487 : checkRefute (okPrefix 487) [1,0,6,5,4,3,2,0,1,1,1,0,1,0,0] 15 7 s487 = true := by decide
private def s488 : RefuteTree := rB [rO 6 [(2,cE 9),(4,cE 11)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h488 : checkRefute (okPrefix 488) [1,1,6,5,4,3,2,0,1,1,1,0,1,0,0] 15 7 s488 = true := by decide
private def s489 : RefuteTree := rB [rO 6 [(2,cE 9),(4,cE 11)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h489 : checkRefute (okPrefix 489) [1,2,6,5,4,3,2,0,1,1,1,0,1,0,0] 15 7 s489 = true := by decide
private def s490 : RefuteTree := rB [rO 6 [(2,cE 9),(4,cE 11)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h490 : checkRefute (okPrefix 490) [1,3,6,5,4,3,2,0,1,1,1,0,1,0,0] 15 7 s490 = true := by decide
private def s491 : RefuteTree := rB [rO 6 [(2,cE 9),(4,cE 11)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h491 : checkRefute (okPrefix 491) [1,4,6,5,4,3,2,0,1,1,1,0,1,0,0] 15 7 s491 = true := by decide
private def s492 : RefuteTree := rB [rO 6 [(2,cE 9),(4,cE 11)],rR 5 (c0 12 [(0,cE 14)]),rR 5 (c0 12 [(0,cE 14)]),rR 5 (c0 12 [(0,cE 14)]),rR 5 (c0 12 [(0,cE 14)]),rO 6 [(2,cE 9),(4,cE 11)],rR 5 (c0 12 [(0,cE 14)]),rR 5 (c0 12 [(0,cE 14)])]
private theorem h492 : checkRefute (okPrefix 492) [1,5,6,5,4,3,2,0,1,1,1,0,1,0,0] 15 7 s492 = true := by decide
private def s493 : RefuteTree := rB [rO 6 [(2,cE 9),(4,cE 11)],rO 8 [(2,cE 9),(3,cE 10)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)],rO 6 [(2,cE 9),(4,cE 11)]]
private theorem h493 : checkRefute (okPrefix 493) [1,7,6,5,4,3,2,0,1,1,1,0,1,0,0] 15 8 s493 = true := by decide
private def s494 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 493,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h494 : checkRefute (okPrefix 494) [7,6,5,4,3,2,0,1,1,1,0,1,0,0] 14 8 s494 = true := by decide
private def s495 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 488,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h495 : checkRefute (okPrefix 495) [1,6,5,4,3,2,0,1,1,1,0,1,0,0] 14 7 s495 = true := by decide
private def s496 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 489,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h496 : checkRefute (okPrefix 496) [2,6,5,4,3,2,0,1,1,1,0,1,0,0] 14 7 s496 = true := by decide
private def s497 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 490,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h497 : checkRefute (okPrefix 497) [3,6,5,4,3,2,0,1,1,1,0,1,0,0] 14 7 s497 = true := by decide
private def s498 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 491,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h498 : checkRefute (okPrefix 498) [4,6,5,4,3,2,0,1,1,1,0,1,0,0] 14 7 s498 = true := by decide
private def s499 : RefuteTree := rB [rO 5 [(0,cE 8),(3,cE 10)],rS 492,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h499 : checkRefute (okPrefix 499) [5,6,5,4,3,2,0,1,1,1,0,1,0,0] 14 7 s499 = true := by decide
private def s500 : RefuteTree := rB [rT 1 14,rS 487,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]]
private theorem h500 : checkRefute (okPrefix 500) [0,6,5,4,3,2,0,1,1,1,0,1,0,0] 14 7 s500 = true := by decide
private def s501 : RefuteTree := rB [rT 1 13,rS 450,rS 451,rS 452,rS 453,rB [rT 2 13,rS 447,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]],rS 449]
private theorem h501 : checkRefute (okPrefix 501) [0,5,4,3,2,0,1,1,1,0,1,0,0] 13 6 s501 = true := by decide
private def s502 : RefuteTree := rB [rB [rT 1 14,rS 454,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]],rS 462,rS 460,rS 463,rS 464,rS 465,rS 461]
private theorem h502 : checkRefute (okPrefix 502) [2,5,4,3,2,0,1,1,1,0,1,0,0] 13 6 s502 = true := by decide
private def s503 : RefuteTree := rB [rB [rT 1 14,rS 466,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]],rS 474,rS 475,rS 476,rS 477,rS 478,rS 473]
private theorem h503 : checkRefute (okPrefix 503) [3,5,4,3,2,0,1,1,1,0,1,0,0] 13 6 s503 = true := by decide
private def s504 : RefuteTree := rB [rS 500,rS 495,rS 496,rS 497,rS 498,rS 499,rB [rO 5 [(0,cE 8),(3,cE 10)],rR 6 (c0 13 [(0,cE 14)]),rR 6 (c0 13 [(0,cE 14)]),rR 6 (c0 13 [(0,cE 14)]),rR 6 (c0 13 [(0,cE 14)]),rR 6 (c0 13 [(0,cE 14)]),rO 5 [(0,cE 8),(3,cE 10)],rR 6 (c0 13 [(0,cE 14)])],rS 494]
private theorem h504 : checkRefute (okPrefix 504) [6,5,4,3,2,0,1,1,1,0,1,0,0] 13 7 s504 = true := by decide
private def s505 : RefuteTree := rB [rB [rT 1 14,rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)]),rO 5 [(0,cE 8),(3,cE 10)],rR 4 (c0 11 [(0,cE 13)]),rR 4 (c0 11 [(0,cE 13)])],rS 480,rS 481,rS 482,rS 483,rS 484,rS 479]
private theorem h505 : checkRefute (okPrefix 505) [4,5,4,3,2,0,1,1,1,0,1,0,0] 13 6 s505 = true := by decide
private def s506 : RefuteTree := rB [rS 430,rT 6 7,rB [rS 422,rR 3 (c0 10 [(0,cE 12)]),rR 3 (c0 10 [(0,cE 12)]),rO 5 [(0,cE 8),(3,c0 10 [(0,cE 12)])],rR 3 (c0 10 [(0,cE 12)]),rR 3 (c0 10 [(0,cE 12)])],rB [rS 424,rR 3 (c0 10 [(0,cE 12)]),rR 3 (c0 10 [(0,cE 12)]),rO 5 [(0,cE 8),(3,c0 10 [(0,cE 12)])],rR 3 (c0 10 [(0,cE 12)]),rR 3 (c0 10 [(0,cE 12)])],rS 428,rS 429]
private theorem h506 : checkRefute (okPrefix 506) [3,4,3,2,0,1,1,1,0,1,0,0] 12 5 s506 = true := by decide
private def s507 : RefuteTree := rB [rB [rT 1 13,rS 437,rS 438,rS 439,rB [rT 2 13,rS 434,rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)],rO 5 [(0,cE 8),(3,cE 10)]],rS 436],rT 6 7,rR 4 (c0 11 [(0,cE 12)]),rR 4 (c0 11 [(0,cE 12)]),rS 442,rR 4 (c0 11 [(0,cE 12)])]
private theorem h507 : checkRefute (okPrefix 507) [4,4,3,2,0,1,1,1,0,1,0,0] 12 5 s507 = true := by decide
private def s508 : RefuteTree := rB [rS 501,rT 6 7,rS 502,rS 503,rS 505,rB [rS 486,rR 5 (c0 12 [(0,cE 13)]),rR 5 (c0 12 [(0,cE 13)]),rR 5 (c0 12 [(0,cE 13)]),rR 5 (c0 12 [(0,cE 13)]),rO 6 [(2,cE 9),(5,c0 12 [(0,cE 13)])],rR 5 (c0 12 [(0,cE 13)])],rS 504]
private theorem h508 : checkRefute (okPrefix 508) [5,4,3,2,0,1,1,1,0,1,0,0] 12 6 s508 = true := by decide
private def s509 : RefuteTree := rB [rT 4 8,rT 5 7,rB [rS 316,rT 6 7,rS 317,rR 2 (c0 9 [(0,cE 11)]),rR 2 (c0 9 [(0,cE 11)])],rB [rB [rT 1 13,rR 3 (c0 10 [(0,cE 12)]),rR 3 (c0 10 [(0,cE 12)]),rO 5 [(0,cE 8),(3,c0 10 [(0,cE 12)])],rR 3 (c0 10 [(0,cE 12)])],rT 6 7,rS 321,rR 2 (c0 9 [(0,cE 11)]),rR 2 (c0 9 [(0,cE 11)])],rS 346]
private theorem h509 : checkRefute (okPrefix 509) [2,3,2,0,1,1,1,0,1,0,0] 11 4 s509 = true := by decide
private def s510 : RefuteTree := rB [rT 4 8,rT 5 7,rB [rS 419,rT 6 7,rS 416,rS 417,rS 418,rB [rB [rT 1 14,rS 399,rO 5 [(0,cE 8),(3,cE 10)],rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)]),rR 2 (c0 9 [(1,cE 12)])],rS 411,rS 412,rS 413,rS 414,rS 415,rS 410]],rS 506,rS 507,rS 508]
private theorem h510 : checkRefute (okPrefix 510) [4,3,2,0,1,1,1,0,1,0,0] 11 5 s510 = true := by decide
private def s511 : RefuteTree := rB [rT 4 8,rT 5 7,rR 3 (c0 10 [(0,cE 11)]),rB [rS 363,rT 6 7,rO 6 [(2,cE 9),(3,c0 11 [(0,cE 12)])],rS 364,rO 6 [(2,cE 9),(3,c0 11 [(0,cE 12)])]],rR 3 (c0 10 [(0,cE 11)])]
private theorem h511 : checkRefute (okPrefix 511) [3,3,2,0,1,1,1,0,1,0,0] 11 4 s511 = true := by decide
private def s512 : RefuteTree := rB [rB [rT 4 8,rT 5 7,rS 112,rB [rT 2 11,rT 6 7,rS 111,rB [rS 64,rR 3 (c0 12 [(0,cE 13)]),rR 3 (c0 12 [(0,cE 13)]),rO 6 [(2,cE 9),(3,c0 12 [(0,cE 13)])],rR 3 (c0 12 [(0,cE 13)])],rS 110]],rT 5 6,rS 141,rR 2 (c0 9 [(0,cE 10)])]
private theorem h512 : checkRefute (okPrefix 512) [2,2,0,1,1,1,0,1,0,0] 10 3 s512 = true := by decide
private def s513 : RefuteTree := rB [rB [rT 1 8,rT 3 6,rB [rT 2 8,rT 3 7,rS 512,rB [rB [rT 4 8,rT 5 7,rS 305,rB [rT 2 11,rT 6 7,rS 202,rB [rS 188,rR 3 (c0 10 [(0,cE 12)]),rR 3 (c0 10 [(0,cE 12)]),rO 6 [(2,cE 9),(3,c0 12 [(0,cE 13)])],rR 3 (c0 10 [(0,cE 12)])],rS 201],rS 304],rT 5 6,rS 509,rS 511,rS 510]]],rT 3 5,rR 0 (c0 1 [(1,cE 4)])]
private theorem h513 : checkRefute (okPrefix 513) [1,1,1,0,1,0,0] 7 2 s513 = true := by decide
private def s514 : RefuteTree := rB [rT 1 4,rB [rT 2 4,rB [rB [rT 1 7,rT 3 5,rB [rT 2 7,rT 3 6,rB [rR 1 (c0 3 [(0,cE 5)]),rR 2 (c0 8 [(0,cE 9)]),rR 1 (c0 3 [(0,cE 5)]),rR 1 (c0 3 [(0,cE 5)])],rB [rR 1 (c0 3 [(0,cE 5)]),rS 11,rR 1 (c0 3 [(0,cE 5)]),rR 1 (c0 3 [(0,cE 5)]),rR 1 (c0 3 [(0,cE 5)])]]],rS 513,rR 0 (c0 1 [(1,cE 4)])],rR 1 (cE 3)],rO 1 [(1,cE 3)]]
private theorem h514 : checkRefute (okPrefix 514) [0,1,0,0] 4 2 s514 = true := by decide

private def rootTree : RefuteTree := rB [rB [rB [rT 1 2,rB [rS 514,rO 2 [],rO 2 [(1,cE 3)]]],rR 0 (cE 1)]]
private theorem h_root : checkRefute (okPrefix 515) [] 0 0 rootTree = true := by decide

private theorem okSplit {b l r : Bool} (h : cond b l r = true)
    (hf : r = true → False) (ht : l = true → False) : False := by
  cases b
  · exact hf h
  · exact ht h

private theorem okLeaf {k : ℕ} {χ : ℕ → Fin k} {bound id n m : ℕ} {w : List ℕ} {φ : ℕ → Fin k}
    (hk : 3 ≤ k) (H : ¬ HasWeakMonoSum k (k * B (k - 1)) χ)
    (ih : ∀ b < bound, ∀ j w' n' m', okPrefix b j w' n' m' = true → ∀ φ', MatchesWord w' n' m' φ' χ → False)
    (hid : id < bound) (hMW : MatchesWord w n m φ χ)
    {idx n0 m0 : ℕ} {w0 : List ℕ} {t : RefuteTree}
    (hok : ((id == idx) && (w == w0) && (n == n0) && (m == m0)) = true)
    (hsub : checkRefute (okPrefix idx) w0 n0 m0 t = true)
    (hn : Nat.ble n0 20 = true) : False := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  exact checkRefute_sound_aux hk H (fun j w' n' m' h => ih id hid j w' n' m' h)
    (refuteSize t) t (le_refl _) _ n m φ (Nat.ble_eq ▸ hn) hMW hsub

private theorem h_okSub_sound {k : ℕ} (hk : 3 ≤ k) {χ : ℕ → Fin k}
    (H : ¬ HasWeakMonoSum k (k * B (k - 1)) χ) :
    ∀ id w n m, okPrefix 515 id w n m = true → ∀ φ, MatchesWord w n m φ χ → False := by
  suffices hmain : ∀ bound id w n m, okPrefix bound id w n m = true → ∀ φ, MatchesWord w n m φ χ → False from
    hmain 515
  intro bound
  induction bound using Nat.strong_induction_on with
  | ind bound ih =>
    intro id w n m hok φ hMW
    simp only [okPrefix, Bool.and_eq_true, Nat.blt_eq] at hok
    obtain ⟨hid_lt, h⟩ := hok
    let L := @okLeaf k χ bound id n m w φ hk H ih hid_lt hMW
    dsimp only [okRootSub] at h
    exact okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h514 rfl) (fun h=>L h h513 rfl)) (fun h=>L h h512 rfl)) (fun h=>okSplit h (fun h=>L h h511 rfl) (fun h=>L h h510 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h509 rfl) (fun h=>L h h508 rfl)) (fun h=>okSplit h (fun h=>L h h507 rfl) (fun h=>L h h506 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h505 rfl) (fun h=>L h h504 rfl)) (fun h=>okSplit h (fun h=>L h h503 rfl) (fun h=>L h h502 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h501 rfl) (fun h=>L h h500 rfl)) (fun h=>okSplit h (fun h=>L h h499 rfl) (fun h=>L h h498 rfl))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h497 rfl) (fun h=>L h h496 rfl)) (fun h=>okSplit h (fun h=>L h h495 rfl) (fun h=>L h h494 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h493 rfl) (fun h=>L h h492 rfl)) (fun h=>okSplit h (fun h=>L h h491 rfl) (fun h=>L h h490 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h489 rfl) (fun h=>L h h488 rfl)) (fun h=>okSplit h (fun h=>L h h487 rfl) (fun h=>L h h486 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h485 rfl) (fun h=>L h h484 rfl)) (fun h=>okSplit h (fun h=>L h h483 rfl) (fun h=>L h h482 rfl)))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h481 rfl) (fun h=>L h h480 rfl)) (fun h=>okSplit h (fun h=>L h h479 rfl) (fun h=>L h h478 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h477 rfl) (fun h=>L h h476 rfl)) (fun h=>okSplit h (fun h=>L h h475 rfl) (fun h=>L h h474 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h473 rfl) (fun h=>L h h472 rfl)) (fun h=>okSplit h (fun h=>L h h471 rfl) (fun h=>L h h470 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h469 rfl) (fun h=>L h h468 rfl)) (fun h=>okSplit h (fun h=>L h h467 rfl) (fun h=>L h h466 rfl))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h465 rfl) (fun h=>L h h464 rfl)) (fun h=>okSplit h (fun h=>L h h463 rfl) (fun h=>L h h462 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h461 rfl) (fun h=>L h h460 rfl)) (fun h=>okSplit h (fun h=>L h h459 rfl) (fun h=>L h h458 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h457 rfl) (fun h=>L h h456 rfl)) (fun h=>okSplit h (fun h=>L h h455 rfl) (fun h=>L h h454 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h453 rfl) (fun h=>L h h452 rfl)) (fun h=>okSplit h (fun h=>L h h451 rfl) (fun h=>L h h450 rfl))))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h449 rfl) (fun h=>L h h448 rfl)) (fun h=>okSplit h (fun h=>L h h447 rfl) (fun h=>L h h446 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h445 rfl) (fun h=>L h h444 rfl)) (fun h=>okSplit h (fun h=>L h h443 rfl) (fun h=>L h h442 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h441 rfl) (fun h=>L h h440 rfl)) (fun h=>okSplit h (fun h=>L h h439 rfl) (fun h=>L h h438 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h437 rfl) (fun h=>L h h436 rfl)) (fun h=>okSplit h (fun h=>L h h435 rfl) (fun h=>L h h434 rfl))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h433 rfl) (fun h=>L h h432 rfl)) (fun h=>okSplit h (fun h=>L h h431 rfl) (fun h=>L h h430 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h429 rfl) (fun h=>L h h428 rfl)) (fun h=>okSplit h (fun h=>L h h427 rfl) (fun h=>L h h426 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h425 rfl) (fun h=>L h h424 rfl)) (fun h=>okSplit h (fun h=>L h h423 rfl) (fun h=>L h h422 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h421 rfl) (fun h=>L h h420 rfl)) (fun h=>okSplit h (fun h=>L h h419 rfl) (fun h=>L h h418 rfl)))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h417 rfl) (fun h=>L h h416 rfl)) (fun h=>okSplit h (fun h=>L h h415 rfl) (fun h=>L h h414 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h413 rfl) (fun h=>L h h412 rfl)) (fun h=>okSplit h (fun h=>L h h411 rfl) (fun h=>L h h410 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h409 rfl) (fun h=>L h h408 rfl)) (fun h=>okSplit h (fun h=>L h h407 rfl) (fun h=>L h h406 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h405 rfl) (fun h=>L h h404 rfl)) (fun h=>okSplit h (fun h=>L h h403 rfl) (fun h=>L h h402 rfl))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h401 rfl) (fun h=>L h h400 rfl)) (fun h=>okSplit h (fun h=>L h h399 rfl) (fun h=>L h h398 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h397 rfl) (fun h=>L h h396 rfl)) (fun h=>okSplit h (fun h=>L h h395 rfl) (fun h=>L h h394 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h393 rfl) (fun h=>L h h392 rfl)) (fun h=>okSplit h (fun h=>L h h391 rfl) (fun h=>L h h390 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h389 rfl) (fun h=>L h h388 rfl)) (fun h=>okSplit h (fun h=>L h h387 rfl) (fun h=>L h h386 rfl)))))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h385 rfl) (fun h=>L h h384 rfl)) (fun h=>L h h383 rfl)) (fun h=>okSplit h (fun h=>L h h382 rfl) (fun h=>L h h381 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h380 rfl) (fun h=>L h h379 rfl)) (fun h=>okSplit h (fun h=>L h h378 rfl) (fun h=>L h h377 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h376 rfl) (fun h=>L h h375 rfl)) (fun h=>okSplit h (fun h=>L h h374 rfl) (fun h=>L h h373 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h372 rfl) (fun h=>L h h371 rfl)) (fun h=>okSplit h (fun h=>L h h370 rfl) (fun h=>L h h369 rfl))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h368 rfl) (fun h=>L h h367 rfl)) (fun h=>okSplit h (fun h=>L h h366 rfl) (fun h=>L h h365 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h364 rfl) (fun h=>L h h363 rfl)) (fun h=>okSplit h (fun h=>L h h362 rfl) (fun h=>L h h361 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h360 rfl) (fun h=>L h h359 rfl)) (fun h=>okSplit h (fun h=>L h h358 rfl) (fun h=>L h h357 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h356 rfl) (fun h=>L h h355 rfl)) (fun h=>okSplit h (fun h=>L h h354 rfl) (fun h=>L h h353 rfl)))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h352 rfl) (fun h=>L h h351 rfl)) (fun h=>okSplit h (fun h=>L h h350 rfl) (fun h=>L h h349 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h348 rfl) (fun h=>L h h347 rfl)) (fun h=>okSplit h (fun h=>L h h346 rfl) (fun h=>L h h345 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h344 rfl) (fun h=>L h h343 rfl)) (fun h=>okSplit h (fun h=>L h h342 rfl) (fun h=>L h h341 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h340 rfl) (fun h=>L h h339 rfl)) (fun h=>okSplit h (fun h=>L h h338 rfl) (fun h=>L h h337 rfl))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h336 rfl) (fun h=>L h h335 rfl)) (fun h=>okSplit h (fun h=>L h h334 rfl) (fun h=>L h h333 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h332 rfl) (fun h=>L h h331 rfl)) (fun h=>okSplit h (fun h=>L h h330 rfl) (fun h=>L h h329 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h328 rfl) (fun h=>L h h327 rfl)) (fun h=>okSplit h (fun h=>L h h326 rfl) (fun h=>L h h325 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h324 rfl) (fun h=>L h h323 rfl)) (fun h=>okSplit h (fun h=>L h h322 rfl) (fun h=>L h h321 rfl))))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h320 rfl) (fun h=>L h h319 rfl)) (fun h=>okSplit h (fun h=>L h h318 rfl) (fun h=>L h h317 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h316 rfl) (fun h=>L h h315 rfl)) (fun h=>okSplit h (fun h=>L h h314 rfl) (fun h=>L h h313 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h312 rfl) (fun h=>L h h311 rfl)) (fun h=>okSplit h (fun h=>L h h310 rfl) (fun h=>L h h309 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h308 rfl) (fun h=>L h h307 rfl)) (fun h=>okSplit h (fun h=>L h h306 rfl) (fun h=>L h h305 rfl))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h304 rfl) (fun h=>L h h303 rfl)) (fun h=>okSplit h (fun h=>L h h302 rfl) (fun h=>L h h301 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h300 rfl) (fun h=>L h h299 rfl)) (fun h=>okSplit h (fun h=>L h h298 rfl) (fun h=>L h h297 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h296 rfl) (fun h=>L h h295 rfl)) (fun h=>okSplit h (fun h=>L h h294 rfl) (fun h=>L h h293 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h292 rfl) (fun h=>L h h291 rfl)) (fun h=>okSplit h (fun h=>L h h290 rfl) (fun h=>L h h289 rfl)))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h288 rfl) (fun h=>L h h287 rfl)) (fun h=>okSplit h (fun h=>L h h286 rfl) (fun h=>L h h285 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h284 rfl) (fun h=>L h h283 rfl)) (fun h=>okSplit h (fun h=>L h h282 rfl) (fun h=>L h h281 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h280 rfl) (fun h=>L h h279 rfl)) (fun h=>okSplit h (fun h=>L h h278 rfl) (fun h=>L h h277 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h276 rfl) (fun h=>L h h275 rfl)) (fun h=>okSplit h (fun h=>L h h274 rfl) (fun h=>L h h273 rfl))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h272 rfl) (fun h=>L h h271 rfl)) (fun h=>okSplit h (fun h=>L h h270 rfl) (fun h=>L h h269 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h268 rfl) (fun h=>L h h267 rfl)) (fun h=>okSplit h (fun h=>L h h266 rfl) (fun h=>L h h265 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h264 rfl) (fun h=>L h h263 rfl)) (fun h=>okSplit h (fun h=>L h h262 rfl) (fun h=>L h h261 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h260 rfl) (fun h=>L h h259 rfl)) (fun h=>okSplit h (fun h=>L h h258 rfl) (fun h=>L h h257 rfl))))))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h256 rfl) (fun h=>L h h255 rfl)) (fun h=>L h h254 rfl)) (fun h=>okSplit h (fun h=>L h h253 rfl) (fun h=>L h h252 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h251 rfl) (fun h=>L h h250 rfl)) (fun h=>okSplit h (fun h=>L h h249 rfl) (fun h=>L h h248 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h247 rfl) (fun h=>L h h246 rfl)) (fun h=>okSplit h (fun h=>L h h245 rfl) (fun h=>L h h244 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h243 rfl) (fun h=>L h h242 rfl)) (fun h=>okSplit h (fun h=>L h h241 rfl) (fun h=>L h h240 rfl))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h239 rfl) (fun h=>L h h238 rfl)) (fun h=>okSplit h (fun h=>L h h237 rfl) (fun h=>L h h236 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h235 rfl) (fun h=>L h h234 rfl)) (fun h=>okSplit h (fun h=>L h h233 rfl) (fun h=>L h h232 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h231 rfl) (fun h=>L h h230 rfl)) (fun h=>okSplit h (fun h=>L h h229 rfl) (fun h=>L h h228 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h227 rfl) (fun h=>L h h226 rfl)) (fun h=>okSplit h (fun h=>L h h225 rfl) (fun h=>L h h224 rfl)))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h223 rfl) (fun h=>L h h222 rfl)) (fun h=>okSplit h (fun h=>L h h221 rfl) (fun h=>L h h220 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h219 rfl) (fun h=>L h h218 rfl)) (fun h=>okSplit h (fun h=>L h h217 rfl) (fun h=>L h h216 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h215 rfl) (fun h=>L h h214 rfl)) (fun h=>okSplit h (fun h=>L h h213 rfl) (fun h=>L h h212 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h211 rfl) (fun h=>L h h210 rfl)) (fun h=>okSplit h (fun h=>L h h209 rfl) (fun h=>L h h208 rfl))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h207 rfl) (fun h=>L h h206 rfl)) (fun h=>okSplit h (fun h=>L h h205 rfl) (fun h=>L h h204 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h203 rfl) (fun h=>L h h202 rfl)) (fun h=>okSplit h (fun h=>L h h201 rfl) (fun h=>L h h200 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h199 rfl) (fun h=>L h h198 rfl)) (fun h=>okSplit h (fun h=>L h h197 rfl) (fun h=>L h h196 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h195 rfl) (fun h=>L h h194 rfl)) (fun h=>okSplit h (fun h=>L h h193 rfl) (fun h=>L h h192 rfl))))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h191 rfl) (fun h=>L h h190 rfl)) (fun h=>okSplit h (fun h=>L h h189 rfl) (fun h=>L h h188 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h187 rfl) (fun h=>L h h186 rfl)) (fun h=>okSplit h (fun h=>L h h185 rfl) (fun h=>L h h184 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h183 rfl) (fun h=>L h h182 rfl)) (fun h=>okSplit h (fun h=>L h h181 rfl) (fun h=>L h h180 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h179 rfl) (fun h=>L h h178 rfl)) (fun h=>okSplit h (fun h=>L h h177 rfl) (fun h=>L h h176 rfl))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h175 rfl) (fun h=>L h h174 rfl)) (fun h=>okSplit h (fun h=>L h h173 rfl) (fun h=>L h h172 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h171 rfl) (fun h=>L h h170 rfl)) (fun h=>okSplit h (fun h=>L h h169 rfl) (fun h=>L h h168 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h167 rfl) (fun h=>L h h166 rfl)) (fun h=>okSplit h (fun h=>L h h165 rfl) (fun h=>L h h164 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h163 rfl) (fun h=>L h h162 rfl)) (fun h=>okSplit h (fun h=>L h h161 rfl) (fun h=>L h h160 rfl)))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h159 rfl) (fun h=>L h h158 rfl)) (fun h=>okSplit h (fun h=>L h h157 rfl) (fun h=>L h h156 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h155 rfl) (fun h=>L h h154 rfl)) (fun h=>okSplit h (fun h=>L h h153 rfl) (fun h=>L h h152 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h151 rfl) (fun h=>L h h150 rfl)) (fun h=>okSplit h (fun h=>L h h149 rfl) (fun h=>L h h148 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h147 rfl) (fun h=>L h h146 rfl)) (fun h=>okSplit h (fun h=>L h h145 rfl) (fun h=>L h h144 rfl))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h143 rfl) (fun h=>L h h142 rfl)) (fun h=>okSplit h (fun h=>L h h141 rfl) (fun h=>L h h140 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h139 rfl) (fun h=>L h h138 rfl)) (fun h=>okSplit h (fun h=>L h h137 rfl) (fun h=>L h h136 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h135 rfl) (fun h=>L h h134 rfl)) (fun h=>okSplit h (fun h=>L h h133 rfl) (fun h=>L h h132 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h131 rfl) (fun h=>L h h130 rfl)) (fun h=>okSplit h (fun h=>L h h129 rfl) (fun h=>L h h128 rfl)))))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h127 rfl) (fun h=>L h h126 rfl)) (fun h=>okSplit h (fun h=>L h h125 rfl) (fun h=>L h h124 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h123 rfl) (fun h=>L h h122 rfl)) (fun h=>okSplit h (fun h=>L h h121 rfl) (fun h=>L h h120 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h119 rfl) (fun h=>L h h118 rfl)) (fun h=>okSplit h (fun h=>L h h117 rfl) (fun h=>L h h116 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h115 rfl) (fun h=>L h h114 rfl)) (fun h=>okSplit h (fun h=>L h h113 rfl) (fun h=>L h h112 rfl))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h111 rfl) (fun h=>L h h110 rfl)) (fun h=>okSplit h (fun h=>L h h109 rfl) (fun h=>L h h108 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h107 rfl) (fun h=>L h h106 rfl)) (fun h=>okSplit h (fun h=>L h h105 rfl) (fun h=>L h h104 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h103 rfl) (fun h=>L h h102 rfl)) (fun h=>okSplit h (fun h=>L h h101 rfl) (fun h=>L h h100 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h99 rfl) (fun h=>L h h98 rfl)) (fun h=>okSplit h (fun h=>L h h97 rfl) (fun h=>L h h96 rfl)))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h95 rfl) (fun h=>L h h94 rfl)) (fun h=>okSplit h (fun h=>L h h93 rfl) (fun h=>L h h92 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h91 rfl) (fun h=>L h h90 rfl)) (fun h=>okSplit h (fun h=>L h h89 rfl) (fun h=>L h h88 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h87 rfl) (fun h=>L h h86 rfl)) (fun h=>okSplit h (fun h=>L h h85 rfl) (fun h=>L h h84 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h83 rfl) (fun h=>L h h82 rfl)) (fun h=>okSplit h (fun h=>L h h81 rfl) (fun h=>L h h80 rfl))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h79 rfl) (fun h=>L h h78 rfl)) (fun h=>okSplit h (fun h=>L h h77 rfl) (fun h=>L h h76 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h75 rfl) (fun h=>L h h74 rfl)) (fun h=>okSplit h (fun h=>L h h73 rfl) (fun h=>L h h72 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h71 rfl) (fun h=>L h h70 rfl)) (fun h=>okSplit h (fun h=>L h h69 rfl) (fun h=>L h h68 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h67 rfl) (fun h=>L h h66 rfl)) (fun h=>okSplit h (fun h=>L h h65 rfl) (fun h=>L h h64 rfl))))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h63 rfl) (fun h=>L h h62 rfl)) (fun h=>okSplit h (fun h=>L h h61 rfl) (fun h=>L h h60 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h59 rfl) (fun h=>L h h58 rfl)) (fun h=>okSplit h (fun h=>L h h57 rfl) (fun h=>L h h56 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h55 rfl) (fun h=>L h h54 rfl)) (fun h=>okSplit h (fun h=>L h h53 rfl) (fun h=>L h h52 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h51 rfl) (fun h=>L h h50 rfl)) (fun h=>okSplit h (fun h=>L h h49 rfl) (fun h=>L h h48 rfl))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h47 rfl) (fun h=>L h h46 rfl)) (fun h=>okSplit h (fun h=>L h h45 rfl) (fun h=>L h h44 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h43 rfl) (fun h=>L h h42 rfl)) (fun h=>okSplit h (fun h=>L h h41 rfl) (fun h=>L h h40 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h39 rfl) (fun h=>L h h38 rfl)) (fun h=>okSplit h (fun h=>L h h37 rfl) (fun h=>L h h36 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h35 rfl) (fun h=>L h h34 rfl)) (fun h=>okSplit h (fun h=>L h h33 rfl) (fun h=>L h h32 rfl)))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h31 rfl) (fun h=>L h h30 rfl)) (fun h=>okSplit h (fun h=>L h h29 rfl) (fun h=>L h h28 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h27 rfl) (fun h=>L h h26 rfl)) (fun h=>okSplit h (fun h=>L h h25 rfl) (fun h=>L h h24 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h23 rfl) (fun h=>L h h22 rfl)) (fun h=>okSplit h (fun h=>L h h21 rfl) (fun h=>L h h20 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h19 rfl) (fun h=>L h h18 rfl)) (fun h=>okSplit h (fun h=>L h h17 rfl) (fun h=>L h h16 rfl))))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h15 rfl) (fun h=>L h h14 rfl)) (fun h=>okSplit h (fun h=>L h h13 rfl) (fun h=>L h h12 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h11 rfl) (fun h=>L h h10 rfl)) (fun h=>okSplit h (fun h=>L h h9 rfl) (fun h=>L h h8 rfl)))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h7 rfl) (fun h=>L h h6 rfl)) (fun h=>okSplit h (fun h=>L h h5 rfl) (fun h=>L h h4 rfl))) (fun h=>okSplit h (fun h=>okSplit h (fun h=>L h h3 rfl) (fun h=>L h h2 rfl)) (fun h=>okSplit h (fun h=>L h h1 rfl) (fun h=>L h h0 rfl)))))))))

/-! ### Main theorems -/

/-- If `k ≥ 3` and `χ : ℕ → Fin k` has no weak monochromatic solution in `1, …, N`,
then `N ≤ k * B (k - 1) - 1` (strictly below `k * B (k - 1)`). -/
theorem weakSchur_lt {k N : ℕ} (hk : 3 ≤ k) (χ : ℕ → Fin k) (H : ¬ HasWeakMonoSum k N χ) :
    N ≤ k * B (k - 1) - 1 := by
  have hk1 : 1 ≤ k := by omega
  have hle : N ≤ k * B (k - 1) := by
    have hsum : ∑ c : Fin k, ((Finset.Icc 1 N).filter (fun s => χ s = c)).card = N := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := χ) (s := Finset.Icc 1 N) (t := (Finset.univ : Finset (Fin k)))
        (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _))
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hfib
      exact hfib.symm
    calc N = ∑ c : Fin k, ((Finset.Icc 1 N).filter (fun s => χ s = c)).card := hsum.symm
      _ = ∑ c : Fin k, (patSet N χ [(0, c)]).card :=
          Finset.sum_congr rfl fun c _ => by rw [patSet_singleton]
      _ ≤ ∑ _c : Fin k, B (k - 1) := Finset.sum_le_sum fun c _ =>
          pat_card_le H (k - 1) [(0, c)] (List.cons_ne_nil _ _) (by simp) (by simp; omega)
      _ = k * B (k - 1) := by
          rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin]
  have hne : N ≠ k * B (k - 1) := by
    intro heq
    subst heq
    exact weakSchur_lt_of_tree hk H (h_okSub_sound hk H) h_root
  omega

/-- **`WS(k) ≤ k * B (k - 1) - 1` for every `k ≥ 3`.** -/
theorem weakUpperBound_strict {k : ℕ} (hk : 3 ≤ k) :
    Schur.WeakUpperBound k (k * B (k - 1) - 1) := by
  intro χ
  by_cases h : HasWeakMonoSum k (k * B (k - 1) - 1 + 1) χ
  · exact h
  · have hlt := weakSchur_lt hk χ h
    have hge := N_ge_30 hk
    omega

/-- The strict bound, from the evaluated value of `k * B (k - 1) - 1`. -/
theorem weakUpperBound_strict_of_eq {k n : ℕ} (hk : 3 ≤ k)
    (h : k * B (k - 1) - 1 = n) : Schur.WeakUpperBound k n :=
  h ▸ weakUpperBound_strict hk

/-- `WS(5) ≤ 649`. -/
theorem weakUpper_5_649 : Schur.WeakUpperBound 5 649 :=
  weakUpperBound_strict_of_eq (by decide) (by decide)

/-- `WS(6) ≤ 3911`. -/
theorem weakUpper_6_3911 : Schur.WeakUpperBound 6 3911 :=
  weakUpperBound_strict_of_eq (by decide) (by decide)

/-- `WS(7) ≤ 27397`. -/
theorem weakUpper_7_27397 : Schur.WeakUpperBound 7 27397 :=
  weakUpperBound_strict_of_eq (by decide) (by decide)

/-- `WS(8) ≤ 219199`. -/
theorem weakUpper_8_219199 : Schur.WeakUpperBound 8 219199 :=
  weakUpperBound_strict_of_eq (by decide) (by decide)

/-- `WS(9) ≤ 1972817`. -/
theorem weakUpper_9_1972817 : Schur.WeakUpperBound 9 1972817 :=
  weakUpperBound_strict_of_eq (by decide) (by decide)

/-- `WS(10) ≤ 19728199`. -/
theorem weakUpper_10_19728199 : Schur.WeakUpperBound 10 19728199 :=
  weakUpperBound_strict_of_eq (by decide) (by decide)

/-- `WS(11) ≤ 217010221`. -/
theorem weakUpper_11_217010221 : Schur.WeakUpperBound 11 217010221 :=
  weakUpperBound_strict_of_eq (by decide) (by decide)

/-- `WS(12) ≤ 2604122687`. -/
theorem weakUpper_12_2604122687 : Schur.WeakUpperBound 12 2604122687 :=
  weakUpperBound_strict_of_eq (by decide) (by decide)

/-- `WS(13) ≤ 33853594969`. -/
theorem weakUpper_13_33853594969 : Schur.WeakUpperBound 13 33853594969 :=
  weakUpperBound_strict_of_eq (by decide) (by decide)

/-- `WS(14) ≤ 473950329607`. -/
theorem weakUpper_14_473950329607 : Schur.WeakUpperBound 14 473950329607 :=
  weakUpperBound_strict_of_eq (by decide) (by decide)

end LeapsInBounds.Proofs.WeakSchurStrictUpperBound
