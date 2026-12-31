import Init

/- Weak Schur: translated patterns and an internal cut.  All coordinates
   are natural, with the actual colouring restricted to [1,N]. -/
namespace R56

abbrev Colour := Nat → Nat
abbrev Pattern := List (Nat × Nat)

def Weak (c : Colour) (N : Nat) : Prop :=
  ∀ i j, 0 < i → 0 < j → i+j ≤ N → c i = c (i+j) → c j = c (i+j) → i=j

def B : Nat → Nat
  | 0 => 2
  | t+1 => (t+1)*B t + 2

theorem B_eq (n : Nat) : B n = n * B (n-1) + 2 := by
  cases n <;> simp [B]

def Hit (c : Colour) (P : Pattern) (x : Nat) : Prop :=
  ∀ q ∈ P, q.1 < x ∧ c (x-q.1) = q.2

def Covers (c : Colour) (N : Nat) (P : Pattern) (F : List Nat) : Prop :=
  ∀ i, 0 < i → i ≤ N → c i ∈ F ∨ ∃ q ∈ P, c i = q.2

def Valid (c : Colour) (N : Nat) (P : Pattern) (xs : List Nat) : Prop :=
  xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, x ≤ N ∧ Hit c P x

def fiber (xs : List Nat) (g : Colour) (a : Nat) :=
  xs.filter (fun x => decide (g x = a))

def rest (xs : List Nat) (g : Colour) (F : List Nat) :=
  xs.filter (fun x => decide (g x ∉ F))

def billed (xs : List Nat) (g : Colour) (F : List Nat) (cap : Nat) :=
  (F.map (fun a => cap - (fiber xs g a).length)).sum

theorem mem_fiber {xs : List Nat} {g : Colour} {a x : Nat} :
    x ∈ fiber xs g a ↔ x ∈ xs ∧ g x = a := by simp [fiber]

theorem mem_rest {xs : List Nat} {g : Colour} {F : List Nat} {x : Nat} :
    x ∈ rest xs g F ↔ x ∈ xs ∧ g x ∉ F := by simp [rest]

private theorem split_one (xs : List Nat) (g : Colour) (F : List Nat) (a : Nat) :
    (rest xs g F).length ≤ (rest xs g (a::F)).length + (fiber xs g a).length := by
  induction xs with
  | nil => simp [rest]
  | cons x xs ih =>
    simp only [rest, fiber, List.filter_cons, decide_eq_true_eq, List.mem_cons] at *
    by_cases h : g x = a
    · subst a
      by_cases h' : g x ∈ F <;> simp [h'] at ih ⊢ <;> omega
    · by_cases h' : g x ∈ F <;> simp [h, h'] at ih ⊢ <;> omega

-- Omitted children have nonnegative cost. This inequality needs no nodup assumption.
theorem account {xs F : List Nat} {g : Colour} {cap : Nat}
    (hc : ∀ a ∈ F, (fiber xs g a).length ≤ cap) :
    xs.length + billed xs g F cap ≤ (rest xs g F).length + F.length * cap := by
  induction F with
  | nil => simp [rest, billed, List.filter_eq_self.mpr]
  | cons a F ih =>
    have h := hc a (by simp)
    have s := split_one xs g F a
    have t := ih (fun b hb => hc b (List.mem_cons_of_mem _ hb))
    simp only [billed, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

private theorem unique_length {xs : List Nat} (ht : xs.Pairwise (· < ·))
    (hu : ∀ y ∈ xs, ∀ z ∈ xs, y = z) : xs.length ≤ 1 := by
  match xs with
  | [] => decide
  | [_] => simp
  | x::y::l =>
    have h := (List.pairwise_cons.mp ht).1 y (by simp)
    have := hu x (by simp) y (by simp)
    omega

variable {c : Colour} {N : Nat} {P : Pattern} {F xs : List Nat}

theorem same_gap (wc : Weak c N) {x y : Nat} (hxy : x < y) (hy : y ≤ N)
    (hx : Hit c P x) (hz : Hit c P y) {q : Nat × Nat} (hq : q ∈ P)
    (h : c (y-x) = q.2) : y + q.1 = 2*x := by
  obtain ⟨hp, h1⟩ := hx q hq
  have e : x-q.1 + (y-x) = y-q.1 := by omega
  have := wc (x-q.1) (y-x) (by omega) (by omega) (by omega)
    (by rw [e, h1, (hz q hq).2]) (by rw [e, h, (hz q hq).2])
  omega

theorem unique_exception (wc : Weak c N) (cov : Covers c N P F) {x : Nat}
    (hv : Valid c N P (x::xs)) : (rest xs (fun y => c (y-x)) F).length ≤ 1 := by
  obtain ⟨lt, hs⟩ := List.pairwise_cons.mp hv.1
  have hx := (hv.2 x (by simp)).2
  apply unique_length (List.Pairwise.filter _ hs)
  intro y hy z hz
  obtain ⟨my, by'⟩ := mem_rest.mp hy
  obtain ⟨mz, bz⟩ := mem_rest.mp hz
  obtain ⟨ny, py⟩ := hv.2 y (List.mem_cons_of_mem _ my)
  obtain ⟨nz, pz⟩ := hv.2 z (List.mem_cons_of_mem _ mz)
  have ly := lt y my
  have lz := lt z mz
  obtain ⟨p, hp, cy⟩ := (cov (y-x) (by omega) (by omega)).resolve_left by'
  obtain ⟨q, hq, cz⟩ := (cov (z-x) (by omega) (by omega)).resolve_left bz
  have ey := same_gap wc ly ny hx py hp cy
  have ez := same_gap wc lz nz hx pz hq cz
  have eq : q.2 = p.2 := by rw [← (py q hq).2, ← (pz p hp).2, show y-q.1 = z-p.1 by omega]
  have := same_gap wc lz nz hx pz hp (cz.trans eq)
  omega

private theorem add_pivot (cov : Covers c N P F) (hv : Valid c N P xs)
    {u : Nat} (lt : ∀ y ∈ xs, u < y) (b : Nat) :
    Covers c N ((u,b)::P) (F.erase b) ∧
    Valid c N ((u,b)::P) (fiber xs (fun y => c (y-u)) b) := by
  constructor
  · intro i hi hN
    by_cases h : c i = b
    · exact Or.inr ⟨(u,b), by simp, h⟩
    rcases cov i hi hN with h' | ⟨q,hq,h'⟩
    · exact Or.inl ((List.mem_erase_of_ne h).mpr h')
    · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, h'⟩
  · refine ⟨List.Pairwise.filter _ hv.1, ?_⟩
    intro y hy
    obtain ⟨hm,hb⟩ := mem_fiber.mp hy
    refine ⟨(hv.2 y hm).1, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h
    · exact ⟨lt y hm,hb⟩
    · exact (hv.2 y hm).2 q h

theorem pat_cap (wc : Weak c N) (cov : Covers c N P F) (hv : Valid c N P xs) :
    xs.length ≤ B F.length := by
  suffices ∀ n, ∀ (Q : Pattern) (G ys : List Nat), G.length = n →
      Covers c N Q G → Valid c N Q ys → ys.length ≤ B n from this _ P F xs rfl cov hv
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Q G ys len hcov hval
    match ys with
    | [] => exact Nat.zero_le _
    | x::l =>
      have lr := List.pairwise_cons.mp hval.1
      have hl : Valid c N Q l := ⟨lr.2,fun y hy => hval.2 y (List.mem_cons_of_mem _ hy)⟩
      have step : ∀ b ∈ G, (fiber l (fun y => c (y-x)) b).length ≤ B (n-1) := by
        intro b hb
        have pos := List.length_pos_of_mem hb
        have p := add_pivot hcov hl lr.1 b
        exact ih (n-1) (by omega) _ _ _ (by rw [List.length_erase_of_mem hb,len]) p.1 p.2
      have m := account step
      have e := unique_exception wc hcov hval
      rw [len] at m
      rw [B_eq n, List.length_cons]
      omega

theorem ledger (wc : Weak c N) (cov : Covers c N P F) (hv : Valid c N P xs)
    {u : Nat} (lt : ∀ y ∈ xs, u < y) :
    let g := fun y => c (y-u)
    xs.length + billed xs g F (B (F.length-1)) ≤
      (rest xs g F).length + F.length * B (F.length-1) := by
  apply account
  intro b hb
  have p := add_pivot cov hv lt b
  have m := pat_cap wc p.1 p.2
  rwa [List.length_erase_of_mem hb] at m

theorem regular_debit (wc : Weak c N) (cov : Covers c N P F) {x : Nat}
    (hv : Valid c N P (x::xs)) :
    let g := fun y => c (y-x)
    (x::xs).length + billed xs g F (B (F.length-1)) + (1-(rest xs g F).length) ≤ B F.length := by
  have lr := List.pairwise_cons.mp hv.1
  have hl : Valid c N P xs := ⟨lr.2,fun y hy => hv.2 y (List.mem_cons_of_mem _ hy)⟩
  have m := ledger wc cov hl lr.1
  have e := unique_exception wc cov hv
  dsimp only at m ⊢
  rw [B_eq F.length, List.length_cons]
  omega

-- New bridge: take a pivot u strictly between the old pivots 0 and r.
-- The test for the missing left slot only reads indices in [1,r].
def Blocked (c : Colour) (r u b : Nat) : Prop :=
  2*u ≤ r ∨ c (2*u-r) ≠ b

def miss (c : Colour) (r u a b : Nat) : Nat :=
  if c (2*r-u) = a ∧ c (2*(r-u)) = b then 0 else 1

theorem bridge_only (wc : Weak c N) {r u a b y : Nat}
    (pu : 0 < u) (ur : u < r) (cu : c u = a) (cv : c (r-u) = b)
    (block : Blocked c r u b) (yn : y ≤ N) (hit : Hit c [(0,a),(r,b)] y)
    (old : c (y-u) = a ∨ c (y-u) = b) :
    y = 2*r-u ∧ c (2*r-u) = a ∧ c (2*(r-u)) = b := by
  have ce : c y = a := by simpa using (hit (0,a) (by simp)).2
  have ry : r < y := (hit (r,b) (by simp)).1
  have cs : c (y-r) = b := (hit (r,b) (by simp)).2
  rcases old with h | h
  · have e : u+(y-u) = y := by omega
    have eq := wc u (y-u) pu (by omega) (by omega) (by rw [e,cu,ce]) (by rw [e,h,ce])
    have z : 2*u = y := by omega
    rcases block with h' | h'
    · omega
    · exact False.elim (h' (by rwa [z]))
  · have e : r-u+(y-r) = y-u := by omega
    have eq := wc (r-u) (y-r) (by omega) (by omega) (by omega)
      (by rw [e,cv,h]) (by rw [e,cs,h])
    exact ⟨by omega, by rwa [show 2*r-u=y by omega], by rwa [show 2*(r-u)=y-u by omega]⟩

theorem bridge_debit (wc : Weak c N) {r u a b : Nat}
    (pu : 0 < u) (ur : u < r) (cu : c u = a) (cv : c (r-u) = b)
    (block : Blocked c r u b) (cov : Covers c N [(0,a),(r,b)] F)
    (hv : Valid c N [(0,a),(r,b)] xs) :
    xs.length + billed xs (fun y => c (y-u)) F (B (F.length-1)) +
      1 + miss c r u a b ≤ B F.length := by
  let g := fun y => c (y-u)
  have lt : ∀ y ∈ xs, u < y := by
    intro y hy
    have h : r < y := ((hv.2 y hy).2 (r,b) (by simp)).1
    omega
  have exc : ∀ y ∈ rest xs g F,
      y = 2*r-u ∧ c (2*r-u) = a ∧ c (2*(r-u)) = b := by
    intro y hy
    obtain ⟨m,f⟩ := mem_rest.mp hy
    obtain ⟨ny,py⟩ := hv.2 y m
    have uy := lt y m
    obtain ⟨q,hq,hc⟩ := (cov (y-u) (by omega) (by omega)).resolve_left f
    apply bridge_only wc pu ur cu cv block ny py
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact Or.inl hc
    · exact Or.inr hc
  have charge : (rest xs g F).length + miss c r u a b ≤ 1 := by
    have h := unique_length (xs:=rest xs g F) (List.Pairwise.filter _ hv.1)
      (fun y hy z hz => (exc y hy).1.trans (exc z hz).1.symm)
    unfold miss
    split
    · omega
    · rename_i hno
      match he : rest xs g F with
      | [] => decide
      | y :: ys => exact False.elim (hno (exc y (by rw [he]; simp)).2)
  have m := ledger wc cov hv lt
  dsimp only [g] at m charge
  rw [B_eq F.length]
  omega

-- Budget for the full root list [1,N]. The inequality suffices for pooling.
theorem root_budget (wc : Weak c N) {k : Nat} (pal : ∀ x, 0 < x → x ≤ N → c x < k) :
    let l := (List.range (N+1)).filter (fun i => decide (0 < i))
    N + billed l c (List.range k) (B (k-1)) ≤ k * B (k-1) := by
  let l := (List.range (N+1)).filter (fun i => decide (0 < i))
  have ml : ∀ y ∈ l, 0 < y ∧ y ≤ N := by
    intro y hy
    simp [l] at hy
    omega
  have len : l.length = N := by
    unfold l
    clear ml
    suffices ∀ n, ((List.range (n+1)).filter (fun i => decide (0 < i))).length = n from this N
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [List.range_succ (n:=n+1),List.filter_append]; simp [ih]
  have cov : Covers c N [] (List.range k) := by
    intro i hi le
    exact Or.inl (List.mem_range.mpr (pal i hi le))
  have hv : Valid c N [] l := by
    refine ⟨List.Pairwise.filter _ List.pairwise_lt_range, ?_⟩
    intro y hy
    exact ⟨(ml y hy).2, by simp [Hit]⟩
  have m := ledger wc cov hv (u:=0) (fun y hy => (ml y hy).1)
  have he : rest l c (List.range k) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y h
    obtain ⟨my,ne⟩ := mem_rest.mp h
    exact ne (List.mem_range.mpr (pal y (ml y my).1 (ml y my).2))
  simp only [Nat.sub_zero, List.length_range,he,len,List.length_nil,Nat.zero_add] at m
  exact m

-- Both orientations at once. y is always the right endpoint; p is the
-- pivot of the known colour, q the pivot of the variable colour.
theorem lag_budget (wc : Weak c N) {p q r a boundary d : Nat}
    (hr : 0 < r) (cr : c r = a) (orient : p = 0 ∧ q = r ∨ p = r ∧ q = 0)
    (cov : Covers c N [(p,a)] F) (hv : Valid c N [(p,a)] xs)
    (trim : ∀ y ∈ xs, r < y) (size : xs.length + boundary + d = B F.length) :
    billed xs (fun y => c (y-q)) F (B (F.length-1)) +
       (if c (2*r) = a then 0 else 1) + 1 ≤ boundary + d := by
  let g := fun y => c (y-q)
  have lt : ∀ y ∈ xs, q < y := by
    intro y hy
    have := trim y hy
    omega
  have exc : ∀ y ∈ rest xs g F, y = 2*r ∧ c (2*r) = a := by
    intro y hy
    obtain ⟨my,ne⟩ := mem_rest.mp hy
    have ry := trim y my
    have qy := lt y my
    obtain ⟨ny,py⟩ := hv.2 y my
    have cp : c (y-p) = a := (py (p,a) (by simp)).2
    have cq : c (y-q) = a := by
      obtain ⟨b,hb,h⟩ := (cov (y-q) (by omega) (by omega)).resolve_left ne
      simp only [List.mem_singleton] at hb
      rwa [hb] at h
    have both : c y = a ∧ c (y-r) = a := by
      rcases orient with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all only [Nat.sub_zero,and_self]
    have e : r+(y-r)=y := by omega
    have h := wc r (y-r) hr (by omega) (by omega)
      (by rw [e,cr,both.1]) (by rw [e,both.2,both.1])
    exact ⟨by omega, by rw [show 2*r=y by omega,both.1]⟩
  have charge : (rest xs g F).length + (if c (2*r) = a then 0 else 1) ≤ 1 := by
    have h := unique_length (xs:=rest xs g F) (List.Pairwise.filter _ hv.1)
      (fun y hy z hz => (exc y hy).1.trans (exc z hz).1.symm)
    split
    · omega
    · rename_i hno
      match he : rest xs g F with
      | [] => decide
      | y :: ys => exact False.elim (hno (exc y (by rw [he]; simp)).2)
  have m := ledger wc cov hv lt
  dsimp only [g] at m charge
  rw [B_eq F.length] at size
  omega

theorem tail_packing (wc : Weak c N) {s t r : Nat} (small : 2*r ≤ N)
    (lo : N-r < s) (lt : s < t) (hi : t ≤ N) (same : c s = c t) : c (t-s) ≠ c t := by
  intro h
  have e : s + (t-s) = t := by omega
  have := wc s (t-s) (by omega) (by omega) (by omega) (by rwa [e]) (by rwa [e])
  omega

-- Removing the guard destroys the improved bound already at k = 2.
def example8 (n : Nat) : Nat := if n ∈ [1,2,4,8] then 0 else 1

theorem genuine8 : Weak example8 8 := by
  have h : ∀ i j : Fin 9, 0 < i.val → 0 < j.val → i.val+j.val ≤ 8 →
      example8 i.val = example8 (i.val+j.val) →
      example8 j.val = example8 (i.val+j.val) → i.val=j.val := by decide
  intro i j hi hj he
  exact h ⟨i,by omega⟩ ⟨j,by omega⟩ hi hj he

theorem block_is_essential :
    Weak example8 8 ∧ example8 3 = 1 ∧ example8 (4-3) = 0 ∧
    ¬ Blocked example8 4 3 0 ∧
    Covers example8 8 [(0,1),(4,0)] [] ∧
    Valid example8 8 [(0,1),(4,0)] [5,6] ∧
    ¬ ([5,6].length + billed [5,6] (fun y => example8 (y-3)) [] (B 0)
       + 1 + miss example8 4 3 1 0 ≤ B 0) := by
  refine ⟨genuine8, by decide, by decide, ?_, ?_, ?_, by decide⟩
  · unfold Blocked
    decide
  · intro i _ _
    by_cases h : i ∈ [1,2,4,8]
    · exact Or.inr ⟨(4,0), by simp, by simp [example8,h]⟩
    · exact Or.inr ⟨(0,1), by simp, by simp [example8,h]⟩
  · unfold Valid Hit
    simp [List.pairwise_cons, example8]

#print axioms R56.block_is_essential
#print axioms R56.root_budget
#print axioms R56.lag_budget
#print axioms R56.tail_packing
#print axioms R56.pat_cap
#print axioms R56.regular_debit
#print axioms R56.bridge_debit
#print axioms B_eq
#print axioms mem_fiber
#print axioms mem_rest
#print axioms split_one
#print axioms account
#print axioms unique_length
#print axioms same_gap
#print axioms unique_exception
#print axioms add_pivot
#print axioms ledger
#print axioms bridge_only
#print axioms genuine8
end R56
