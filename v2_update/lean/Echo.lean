import Boundary

namespace R61
open R56

variable {c : Colour} {N r a b : Nat} {xs F : List Nat}

theorem paid_cell {g : Nat → Nat} {cap : Nat}
    (hb : b ∈ F) (z : billed xs g F cap = 0) : cap ≤ (fiber xs g b).length := by
  induction F with
  | nil => simp at hb
  | cons j js ih =>
    simp only [billed,List.map_cons,List.sum_cons] at z
    rcases List.mem_cons.mp hb with eq | m
    · subst b
      omega
    · apply ih m
      unfold billed
      omega

def slice (c : Colour) (r b : Nat) (xs : List Nat) :=
  fiber xs (fun y => c (y-r)) b

theorem slice_valid (hv : Valid c N [(0,a)] xs) (trim : ∀ y ∈ xs, r < y) :
    Valid c N [(0,a),(r,b)] (slice c r b xs) := by
  refine ⟨List.Pairwise.filter _ hv.1, ?_⟩
  intro y hy
  obtain ⟨m,col⟩ := mem_fiber.mp hy
  refine ⟨(hv.2 y m).1, ?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact (hv.2 y m).2 (0,a) (by simp)
  · exact ⟨trim y m,col⟩

theorem slice_covers (cov : Covers c N [(0,a)] F) (r t b : Nat) :
    Covers c N (shifted a b r t) (F.erase b) := by
  intro i pos small
  by_cases eq : c i = b
  · exact Or.inr ⟨(t+r,b),by simp [shifted],eq⟩
  rcases cov i pos small with h | ⟨q,hq,col⟩
  · exact Or.inl ((List.mem_erase_of_ne eq).mpr h)
  · obtain rfl := List.mem_singleton.mp hq
    exact Or.inr ⟨(t,a),by simp [shifted],col⟩

/-- If the first r positions of a saturated root contain exactly r as
    their one hit, then the incoming row has no slack. -/
theorem full_row (wc : Weak c N) (pos : 0 < r) (cr : c r = a)
    (cov : Covers c N [(0,a)] F) (hv : Valid c N [(0,a)] xs)
    (trim : ∀ y ∈ xs, r < y) (sat : xs.length + 1 = B F.length) :
    c (2*r) = a ∧ ∀ b ∈ F, B (F.length-1) ≤ (slice c r b xs).length := by
  have h := lag_budget (p:=0) (q:=r) (boundary:=1) (d:=0) wc pos cr
    (Or.inl ⟨rfl,rfl⟩) cov hv trim (by omega)
  split at h
  · rename_i col
    exact ⟨col,fun _ hb => paid_cell (xs:=xs) (g:=fun y => c (y-r)) hb (by omega)⟩
  · omega

def credit (c : Colour) (r a b : Nat) :=
  if c (4*r) = a ∧ c (6*r) = b then [6*r] else []

theorem credit_slot {z : Nat} (ne : a ≠ b) (cr : c r = a)
    (s : Slot c r (2*r) a b z) : z ∈ credit c r a b := by
  rcases s with ⟨_,_,h,_⟩ | ⟨hz,h,k⟩
  · rw [show 2*r-r=r by omega,cr] at h
    exact False.elim (ne h)
  · rw [show 2*r+2*r=4*r by omega] at h
    rw [show 2*(2*r+r)=6*r by omega] at k hz
    simp [credit,h,k,hz]

/-- At a full root, the 2r exterior cut costs at least two positions.
    One is refunded only when both the 4r and 6r tests succeed. -/
theorem terminal_pairs (wc : Weak c N) (pos : 0 < r) (cr : c r = a)
    (small : 3*r ≤ N) (cov : Covers c N [(0,a)] F)
    (hv : Valid c N [(0,a)] xs) (trim : ∀ y ∈ xs, r < y)
    (sat : xs.length + 1 = B F.length) :
    let b := c (3*r)
    2 ≤ (spill N (2*r) (slice c r b xs)).length + (credit c r a b).length := by
  let b := c (3*r)
  obtain ⟨dbl,rows⟩ := full_row wc pos cr cov hv trim sat
  have ne : a ≠ b := by
    intro h
    have col : c (r+2*r) = a := by rw [show r+2*r=3*r by omega]; exact h.symm
    have := wc r (2*r) pos (by omega) (by omega) (cr.trans col.symm) (dbl.trans col.symm)
    omega
  have hb : b ∈ F := by
    rcases cov (3*r) (by omega) small with h | ⟨q,hq,col⟩
    · exact h
    · obtain rfl := List.mem_singleton.mp hq
      exact False.elim (ne col.symm)
  have e : c (2*r+r) = b := by rw [show 2*r+r=3*r by omega]
  have h := exterior_debit (R:=credit c r a b) wc (by omega) dbl e
    (slice_covers cov r (2*r) b) (slice_valid (b:=b) hv trim)
    (fun _ _ s => credit_slot ne cr s)
  rw [List.length_erase_of_mem hb] at h
  have := rows b hb
  change 2 ≤ (spill N (2*r) (slice c r b xs)).length + (credit c r a b).length
  omega

end R61

#print axioms R61.paid_cell
#print axioms R61.slice_valid
#print axioms R61.slice_covers
#print axioms R61.full_row
#print axioms R61.credit_slot
#print axioms R61.terminal_pairs
