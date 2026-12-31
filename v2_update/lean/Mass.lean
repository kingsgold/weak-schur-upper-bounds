prelude
import Capacity

namespace WS62

theorem color_capacity {c : Nat → Nat} {k N : Nat}
    (w : Weak c N) (range : ∀ u, 0 < u → u ≤ N → c u < k)
    (i : Nat) (hi : i < k) :
    (part (List.range' 1 N) c i).length ≤ B (k-1) := by
  have e : ((List.range k).erase i).length = k-1 := by
    rw [List.length_erase_of_mem (List.mem_range.mpr hi), List.length_range]
  rw [← e]
  refine capacity w range _ (fun _ => 0) _
    ((List.pairwise_lt_range' 1).sublist List.filter_sublist) ?_
  intro y hy
  have t := List.mem_filter.mp hy
  obtain ⟨ha,hb⟩ := List.mem_range'_1.mp t.1
  have col : c y = i := eq_of_beq t.2
  refine ⟨by omega, ?_⟩
  intro j hj hn
  by_cases eq : j = i
  · subst j
    exact ⟨ha, by simpa using col⟩
  · exact False.elim (hn ((List.mem_erase_of_ne eq).mpr (List.mem_range.mpr hj)))

def debit (b : Nat) (c : Nat → Nat) (xs : List Nat) (i : Nat) :=
  b - (part xs c i).length

theorem debit_sum (b : Nat) (c : Nat → Nat) (xs : List Nat) (F : List Nat)
    (uniq : F.Nodup) (covers : ∀ y ∈ xs, c y ∈ F)
    (bounds : ∀ i ∈ F, (part xs c i).length ≤ b) :
    (F.map (debit b c xs)).sum + xs.length = F.length*b := by
  induction F generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons y ys => have h := covers y (by simp); simp at h
  | cons i F ih =>
    let r := xs.filter (fun y => !(c y == i))
    obtain ⟨hi,hF⟩ := List.nodup_cons.mp uniq
    have keep : ∀ j ∈ F, part r c j = part xs c j := by
      intro j hj
      have ne : j ≠ i := fun h => hi (h ▸ hj)
      unfold part
      unfold r
      rw [List.filter_filter]
      apply List.filter_congr
      intro y _
      by_cases t : c y = j
      · simp [t, ne]
      · simp [t]
    have cv : ∀ y ∈ r, c y ∈ F := by
      intro y hy
      obtain ⟨hy',he⟩ := List.mem_filter.mp hy
      have ne : c y ≠ i := by simpa using he
      exact (List.mem_cons.mp (covers y hy')).resolve_left ne
    have bd : ∀ j ∈ F, (part r c j).length ≤ b := by
      intro j hj
      rw [keep j hj]
      exact bounds j (List.mem_cons_of_mem i hj)
    have eq : F.map (debit b c r) = F.map (debit b c xs) := by
      apply List.map_congr_left
      intro j hj
      unfold debit
      rw [keep j hj]
    have sub := ih r hF cv bd
    rw [eq] at sub
    have cap := bounds i (by simp)
    have split : xs.length = (part xs c i).length + r.length := part_split xs c i
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    unfold debit at *
    omega

theorem deficit_identity {c : Nat → Nat} {k N D : Nat}
    (w : Weak c N) (range : ∀ u, 0 < u → u ≤ N → c u < k)
    (size : N + D = k*B (k-1)) :
    ((List.range k).map (debit (B (k-1)) c (List.range' 1 N))).sum = D := by
  have cv : ∀ y ∈ List.range' 1 N, c y ∈ List.range k := by
    intro y hy
    obtain ⟨h1,h2⟩ := List.mem_range'_1.mp hy
    exact List.mem_range.mpr (range y h1 (by omega))
  have t := debit_sum (B (k-1)) c _ (List.range k) List.nodup_range cv
    (fun i hi => color_capacity w range i (List.mem_range.mp hi))
  rw [List.length_range', List.length_range] at t
  omega

#print axioms WS62.color_capacity
#print axioms WS62.debit_sum
#print axioms WS62.deficit_identity
end WS62
