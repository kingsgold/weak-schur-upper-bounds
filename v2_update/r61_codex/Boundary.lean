import Interior

namespace R61
open R56 R60

variable {c : Colour} {N t r a b : Nat} {xs F R : List Nat}

def moved (N t : Nat) (xs : List Nat) :=
  (xs.filter (fun y => decide (y+t ≤ N))).map (fun y => y+t)

def spill (N t : Nat) (xs : List Nat) :=
  xs.filter (fun y => decide (N < y+t))

def shifted (a b r t : Nat) : Pattern := [(t,a),(t+r,b)]

theorem balance (N t : Nat) (xs : List Nat) :
    (moved N t xs).length + (spill N t xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [moved, spill, List.length_map, List.filter_cons, decide_eq_true_eq,
      List.length_cons] at *
    by_cases h : x+t ≤ N
    · simp only [ite_eq_left h, ite_eq_right (Nat.not_lt.mpr h), List.length_cons]
      omega
    · simp only [ite_eq_right h, ite_eq_left (Nat.lt_of_not_ge h), List.length_cons]
      omega

theorem moved_valid (hv : Valid c N [(0,a),(r,b)] xs) :
    Valid c N (shifted a b r t) (moved N t xs) := by
  constructor
  · apply List.pairwise_map.mpr
    have h : (xs.filter (fun y => decide (y+t ≤ N))).Pairwise (· < ·) :=
      List.Pairwise.filter _ hv.1
    exact h.imp (fun {i j} hij => show i+t < j+t by omega)
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    obtain ⟨m,n⟩ := List.mem_filter.mp hy
    have hit := (hv.2 y m).2
    have A : 0 < y ∧ c (y-0) = a := hit (0,a) (by simp)
    have B' : r < y ∧ c (y-r) = b := hit (r,b) (by simp)
    refine ⟨of_decide_eq_true n, ?_⟩
    intro p hp
    simp only [shifted,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by dsimp; omega, by dsimp; rw [show y+t-t=y-0 by omega, A.2]⟩
    · exact ⟨by dsimp; omega, by dsimp; rw [show y+t-(t+r)=y-r by omega, B'.2]⟩

/-- A moved old-colour hit has to pay for all the listed coordinates. -/
def Slot (c : Colour) (r t a b z : Nat) : Prop :=
  (z = 2*t ∧ r < t ∧ c (t-r) = b ∧ c (2*t) = a) ∨
  (z = 2*(t+r) ∧ c (t+2*r) = a ∧ c (2*(t+r)) = b)

theorem slot_test {z : Nat} (hz : Hit c (shifted a b r t) z)
    (ex : Right c (shifted a b r t) 0 z) : Slot c r t a b z := by
  obtain ⟨p,hp,_,cp,eq⟩ := ex
  have A : t < z ∧ c (z-t) = a := hz (t,a) (by simp [shifted])
  have B' : t+r < z ∧ c (z-(t+r)) = b := hz (t+r,b) (by simp [shifted])
  simp only [shifted,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · change z+0 = 2*t at eq
    exact Or.inl ⟨by omega,by omega,by rw [← B'.2, show z-(t+r)=t-r by omega],
      by rw [show 2*t=z-0 by omega]; exact cp⟩
  · change z+0 = 2*(t+r) at eq
    exact Or.inr ⟨by omega,by rw [← A.2, show z-t=t+2*r by omega],
      by rw [show 2*(t+r)=z-0 by omega]; exact cp⟩

theorem exterior_debit (wc : Weak c N) (pos : 0 < t)
    (ca : c t = a) (cb : c (t+r) = b)
    (cov : Covers c N (shifted a b r t) F)
    (hv : Valid c N [(0,a),(r,b)] xs)
    (allowed : ∀ z ∈ moved N t xs, Slot c r t a b z → z ∈ R) :
    xs.length + billed (moved N t xs) c F (B (F.length-1)) + 2 ≤
      B F.length + R.length + (spill N t xs).length := by
  have pivot : Interior c (shifted a b r t) 0 := by
    intro p hp
    simp only [shifted,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inr ⟨pos,by simpa using ca⟩
    · exact Or.inr ⟨by dsimp; omega,by simpa using cb⟩
  have v := moved_valid (t:=t) hv
  have h := inside_debit (L:=[]) (R:=R) wc cov pivot v
    (fun z hz => Nat.lt_trans pos (((v.2 z hz).2 (t,a) (by simp [shifted])).1))
    (by intro z _ ex; obtain ⟨p,_,lt,_⟩ := ex; omega)
    (fun z hz ex => allowed z hz (slot_test (v.2 z hz).2 ex))
  simp only [Charge,Nat.sub_zero,List.length_nil,Nat.min_zero,Nat.add_zero] at h
  change (moved N t xs).length + billed (moved N t xs) c F (B (F.length-1)) + 2 ≤ B F.length + R.length at h
  have := balance N t xs
  omega

/-- Removing one partner's witnesses leaves the other fibres intact. -/
theorem erase_partner (xs : List Nat) (g : Nat → Nat) (u v : Nat) (ne : v ≠ u) :
    fiber (rest xs g [u]) g v = fiber xs g v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [fiber,rest,List.filter_cons,decide_eq_true_eq,List.mem_singleton] at *
    by_cases h : g x = u
    · simp only [h, not_true_eq_false, ite_false, ite_eq_right (Ne.symm ne), ih]
    · simp only [ite_eq_left h,List.filter_cons,decide_eq_true_eq,ih]

theorem partition_one (xs : List Nat) (g : Nat → Nat) (u : Nat) :
    (fiber xs g u).length + (rest xs g [u]).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [fiber,rest,List.filter_cons,decide_eq_true_eq,List.mem_singleton,
      List.length_cons] at *
    by_cases h : g x = u <;> simp [h] at * <;> omega

/-- Partner colours have disjoint anchors. Each colour can choose a
    different cut or just its lower bound without a tail. -/
theorem disjoint_sum (g raw actual : Nat → Nat) (uniq : F.Nodup)
    (cost : ∀ j ∈ F, raw j ≤ actual j + (fiber xs g j).length) :
    (F.map raw).sum ≤ (F.map actual).sum + xs.length := by
  induction F generalizing xs with
  | nil => simp
  | cons j js ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp uniq
    have m := ih (xs:=rest xs g [j]) nd (by
      intro i hi
      have ne : i ≠ j := fun e => no (e ▸ hi)
      rw [erase_partner xs g j i ne]
      exact cost i (List.mem_cons_of_mem _ hi))
    have e := partition_one xs g j
    have z := cost j (by simp)
    simp only [List.map_cons,List.sum_cons]
    omega

theorem row_deadline (g raw actual : Nat → Nat) (uniq : F.Nodup)
    (cost : ∀ j ∈ F, raw j ≤ actual j + (fiber xs g j).length)
    {base d edge : Nat} (budget : base + (F.map actual).sum ≤ d + edge) :
    base + (F.map raw).sum ≤ d + (edge + xs.length) := by
  have := disjoint_sum g raw actual uniq cost
  omega
end R61

#print axioms R61.balance
#print axioms R61.moved_valid
#print axioms R61.slot_test
#print axioms R61.exterior_debit
#print axioms R61.erase_partner
#print axioms R61.partition_one
#print axioms R61.disjoint_sum
#print axioms R61.row_deadline
