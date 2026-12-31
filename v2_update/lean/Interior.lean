import Bridge
namespace R60
open R56

variable {c : Colour} {N u : Nat} {P : Pattern} {F xs L R : List Nat}

/-- All marked points see u in their own colour, on either side. -/
def Interior (c : Colour) (P : Pattern) (u : Nat) : Prop :=
  ∀ p ∈ P, (p.1 < u ∧ c (u-p.1) = p.2) ∨ (u < p.1 ∧ c (p.1-u) = p.2)

def Left (c : Colour) (P : Pattern) (u y : Nat) : Prop :=
  ∃ p ∈ P, p.1 < u ∧ c (y-u) = p.2 ∧ y + p.1 = 2*u

def Right (c : Colour) (P : Pattern) (u y : Nat) : Prop :=
  ∃ p ∈ P, u < p.1 ∧ c (y-u) = p.2 ∧ y + u = 2*p.1

theorem locate (wc : Weak c N) (cov : Covers c N P F) (pivot : Interior c P u)
    {y : Nat} (uy : u < y) (yn : y ≤ N) (hy : Hit c P y) (old : c (y-u) ∉ F) :
    Left c P u y ∨ Right c P u y := by
  obtain ⟨p,hp,h⟩ := (cov (y-u) (by omega) (by omega)).resolve_left old
  obtain ⟨py,cy⟩ := hy p hp
  rcases pivot p hp with ⟨a,b⟩ | ⟨a,b⟩
  · have eq : u-p.1 + (y-u) = y-p.1 := by omega
    have := wc (u-p.1) (y-u) (by omega) (by omega) (by omega)
      (by rw [eq,b,cy]) (by rw [eq,h,cy])
    exact .inl ⟨p,hp,a,h,by omega⟩
  · have eq : p.1-u + (y-p.1) = y-u := by omega
    have := wc (p.1-u) (y-p.1) (by omega) (by omega) (by omega)
      (by rw [eq,b,h]) (by rw [eq,cy,h])
    exact .inr ⟨p,hp,a,h,by omega⟩

theorem unique_left (wc : Weak c N) (pivot : Interior c P u)
    {y z : Nat} (hy : Hit c P y) (hz : Hit c P z) (zn : z ≤ N)
    (ly : Left c P u y) (lz : Left c P u z) : y = z := by
  obtain ⟨p,hp,pu,_,ep⟩ := ly
  obtain ⟨q,hq,qu,cq,eq⟩ := lz
  have dye : q.2 = p.2 := by
    rw [← (hy q hq).2, ← (hz p hp).2, show y-q.1 = z-p.1 by omega]
  have col := ((pivot p hp).resolve_right (fun h => by omega)).2
  have sum : u-p.1 + (z-u) = z-p.1 := by omega
  have := wc (u-p.1) (z-u) (by omega) (by omega) (by omega)
    (by rw [sum,col,(hz p hp).2]) (by rw [sum,cq,dye,(hz p hp).2])
  omega

/-- An upper cover need not be sorted or duplicate free. -/
theorem table_count {ys slots : List Nat} (ord : ys.Pairwise (· < ·))
    (sub : ∀ y ∈ ys, y ∈ slots) : ys.length ≤ slots.length := by
  induction ys generalizing slots with
  | nil => simp
  | cons x ys ih =>
    obtain ⟨lt,ht⟩ := List.pairwise_cons.mp ord
    have m := sub x (by simp)
    have h := ih (slots:=slots.erase x) ht (by
      intro y hy
      exact (List.mem_erase_of_ne (Nat.ne_of_gt (lt y hy))).mpr
        (sub y (List.mem_cons_of_mem _ hy)))
    have := List.length_pos_of_mem m
    rw [List.length_erase_of_mem m] at h
    rw [List.length_cons]
    omega

def Charge (c : Colour) (F : List Nat) (u : Nat) (xs : List Nat) :=
  xs.length + billed xs (fun y => c (y-u)) F (B (F.length-1)) + 2

/-- L and R may overapproximate the surviving exceptional slots. -/
theorem inside_debit (wc : Weak c N) (cov : Covers c N P F)
    (pivot : Interior c P u) (hv : Valid c N P xs) (lt : ∀ y ∈ xs, u < y)
    (lc : ∀ y ∈ xs, Left c P u y → y ∈ L)
    (rc : ∀ y ∈ xs, Right c P u y → y ∈ R) :
    Charge c F u xs ≤ B F.length + min 1 L.length + R.length := by
  let g := fun y => c (y-u)
  let ys := rest xs g F
  have ord : ys.Pairwise (· < ·) := List.Pairwise.filter _ hv.1
  have alt : ∀ y ∈ ys, y ∈ R ∨ (y ∈ xs ∧ Left c P u y) := by
    intro y hy
    obtain ⟨m,no⟩ := mem_rest.mp hy
    obtain ⟨yn,h⟩ := hv.2 y m
    rcases locate wc cov pivot (lt y m) yn h no with l | r
    · exact .inr ⟨m,l⟩
    · exact .inl (rc y m r)
  have bound : ys.length ≤ min 1 L.length + R.length := by
    by_cases allR : ∀ y ∈ ys, y ∈ R
    · have := table_count ord allR
      omega
    · have ex : ∃ y ∈ ys, y ∉ R := by
        apply Classical.byContradiction
        intro h
        exact allR (fun y hy => Classical.byContradiction (fun no => h ⟨y,hy,no⟩))
      obtain ⟨z,hz,no⟩ := ex
      obtain ⟨m,lz⟩ := (alt z hz).resolve_left no
      have := List.length_pos_of_mem (lc z m lz)
      have h := table_count (slots:=z::R) ord (by
        intro y hy
        rcases alt y hy with m' | ⟨n,ly⟩
        · exact List.mem_cons_of_mem _ m'
        · exact List.mem_cons.mpr (.inl (unique_left wc pivot (hv.2 y n).2
            (hv.2 z m).2 (hv.2 z m).1 ly lz)))
      rw [List.length_cons] at h
      omega
  have step := ledger wc cov hv lt
  dsimp only [ys,g] at bound step
  unfold Charge
  rw [B_eq F.length]
  omega

theorem tight_right (wc : Weak c N) (cov : Covers c N P F)
    (pivot : Interior c P u) (hv : Valid c N P xs) (lt : ∀ y ∈ xs, u < y)
    (lc : ∀ y ∈ xs, Left c P u y → y ∈ L)
    (rc : ∀ y ∈ xs, Right c P u y → y ∈ R)
    (tight : Charge c F u xs = B F.length + min 1 L.length + R.length) :
    ∀ z ∈ R, z ∈ xs ∧ Right c P u z := by
  intro z hz
  apply Classical.byContradiction
  intro no
  have h := inside_debit (R:=R.erase z) wc cov pivot hv lt lc (by
    intro y hy yr
    have ne : y ≠ z := by intro eq; subst z; exact no ⟨hy,yr⟩
    exact (List.mem_erase_of_ne ne).mpr (rc y hy yr))
  rw [List.length_erase_of_mem hz] at h
  have := List.length_pos_of_mem hz
  omega

theorem tight_left (wc : Weak c N) (cov : Covers c N P F)
    (pivot : Interior c P u) (hv : Valid c N P xs) (lt : ∀ y ∈ xs, u < y)
    (rc : ∀ y ∈ xs, Right c P u y → y ∈ R)
    (tight : Charge c F u xs = B F.length + 1 + R.length) :
    ∃ y ∈ xs, Left c P u y := by
  apply Classical.byContradiction
  intro no
  have h := inside_debit (L:=[]) wc cov pivot hv lt
    (fun y hy l => False.elim (no ⟨y,hy,l⟩)) rc
  simp only [List.length_nil, Nat.min_zero] at h
  omega
end R60
#print axioms R60.locate
#print axioms R60.unique_left
#print axioms R60.table_count
#print axioms R60.inside_debit
#print axioms R60.tight_right
#print axioms R60.tight_left
