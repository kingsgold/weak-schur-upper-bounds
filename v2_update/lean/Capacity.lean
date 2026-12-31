prelude
import Init

namespace WS62

def B : Nat → Nat
  | 0 => 2
  | t+1 => (t+1)*B t + 2

def Weak (c : Nat → Nat) (N : Nat) : Prop :=
  ∀ u v, 0 < u → 0 < v → u + v ≤ N →
    c u = c (u+v) → c v = c (u+v) → u = v

-- The offset function is indexed by color. Its values on free colors are ignored.
def Hit (c : Nat → Nat) (k : Nat) (F : List Nat) (m : Nat → Nat) (y : Nat) : Prop :=
  ∀ i, i < k → i ∉ F → m i < y ∧ c (y - m i) = i

theorem old_eq {c m : Nat → Nat} {N k x y : Nat} {F : List Nat}
    (w : Weak c N) (hx : Hit c k F m x) (hy : Hit c k F m y)
    (h : x < y) (hN : y ≤ N) (hi : c (y-x) < k) (ho : c (y-x) ∉ F) :
    y + m (c (y-x)) = x+x := by
  obtain ⟨hp, e⟩ := hx _ hi ho
  obtain ⟨_, d⟩ := hy _ hi ho
  have t : (x - m (c (y-x))) + (y-x) = y - m (c (y-x)) := by omega
  have r := w (x - m (c (y-x))) (y-x) (by omega) (by omega) (by omega)
    (by rw [t, d, e]) (by rw [t, d])
  omega

theorem unique_old {c m : Nat → Nat} {N k x y z : Nat} {F : List Nat}
    (w : Weak c N) (hx : Hit c k F m x) (hy : Hit c k F m y) (hz : Hit c k F m z)
    (h : x < y) (h' : x < z) (hn : y ≤ N) (hn' : z ≤ N)
    (hi : c (y-x) < k) (hj : c (z-x) < k) (ho : c (y-x) ∉ F) (hp : c (z-x) ∉ F) :
    y = z := by
  have t := old_eq w hx hy h hn hi ho
  have u := old_eq w hx hz h' hn' hj hp
  have v : y - m (c (z-x)) = z - m (c (y-x)) := by omega
  have eq : c (z-x) = c (y-x) :=
    (hy _ hj hp).2.symm.trans ((congrArg c v).trans (hz _ hi ho).2)
  rw [eq] at u
  omega

def part (xs : List Nat) (g : Nat → Nat) (i : Nat) : List Nat :=
  xs.filter (fun y => g y == i)

theorem part_split (xs : List Nat) (g : Nat → Nat) (i : Nat) :
    xs.length = (part xs g i).length + (xs.filter (fun y => !(g y == i))).length := by
  unfold part
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases e : g y = i <;> simp [e] <;> omega

theorem count_groups (F xs : List Nat) (g : Nat → Nat) (b : Nat)
    (ord : xs.Pairwise (· < ·))
    (lim : ∀ i ∈ F, (part xs g i).length ≤ b)
    (exc : ∀ y ∈ xs, ∀ z ∈ xs, g y ∉ F → g z ∉ F → y = z) :
    xs.length ≤ F.length*b + 1 := by
  induction F generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons y ys =>
      cases ys with
      | nil => simp
      | cons z zs =>
        have eq := exc y (by simp) z (by simp) (by simp) (by simp)
        have lt : y < z := (List.pairwise_cons.mp ord).1 z (by simp)
        omega
  | cons i F ih =>
    let r := xs.filter (fun y => !(g y == i))
    have rr : ∀ y ∈ r, y ∈ xs ∧ g y ≠ i := by simp [r]
    have hlim : ∀ j ∈ F, (part r g j).length ≤ b := by
      intro j hj
      have sub : r.Sublist xs := List.filter_sublist
      exact Nat.le_trans (sub.filter _).length_le (lim j (by simp [hj]))
    have he : ∀ y ∈ r, ∀ z ∈ r, g y ∉ F → g z ∉ F → y = z := by
      intro y hy z hz fy fz
      exact exc y (rr y hy).1 z (rr z hz).1 (by simp [(rr y hy).2, fy])
        (by simp [(rr z hz).2, fz])
    have bound := ih r (ord.sublist List.filter_sublist) hlim he
    have top := lim i (by simp)
    have e : xs.length = (part xs g i).length + r.length := part_split xs g i
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem extend {c m : Nat → Nat} {k x y i : Nat} {F : List Nat}
    (hy : Hit c k F m y) (h : x < y) (e : c (y-x) = i) :
    Hit c k (F.erase i) (fun j => if j = i then x else m j) y := by
  intro j hj hn
  by_cases he : j = i
  · subst j
    simpa using And.intro h e
  · have no : j ∉ F := by
      intro t
      exact hn ((List.mem_erase_of_ne he).mpr t)
    simpa [he] using hy j hj no

theorem capacity {c : Nat → Nat} {k N : Nat}
    (w : Weak c N) (range : ∀ u, 0 < u → u ≤ N → c u < k)
    (F : List Nat) (m : Nat → Nat) (xs : List Nat)
    (ord : xs.Pairwise (· < ·)) (dom : ∀ y ∈ xs, y ≤ N ∧ Hit c k F m y) :
    xs.length ≤ B F.length := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons x ys =>
    have hx := (dom x (by simp)).2
    have lt := (List.pairwise_cons.mp ord).1
    have rest : ∀ y ∈ ys, y ≤ N ∧ Hit c k F m y :=
      fun y hy => dom y (List.mem_cons_of_mem _ hy)
    let g := fun y => c (y-x)
    have lim : ∀ i ∈ F, (part ys g i).length ≤ B (F.length-1) := by
      intro i hi
      have hlen : (F.erase i).length = F.length - 1 := List.length_erase_of_mem hi
      rw [← hlen]
      refine capacity w range (F.erase i) (fun j => if j = i then x else m j) (part ys g i)
        ((List.pairwise_cons.mp ord).2.sublist List.filter_sublist) ?_
      intro y hy
      obtain ⟨h, he⟩ := List.mem_filter.mp hy
      exact ⟨(rest y h).1, extend (rest y h).2 (lt y h) (eq_of_beq he)⟩
    have exc : ∀ y ∈ ys, ∀ z ∈ ys, g y ∉ F → g z ∉ F → y = z := by
      intro y hy z hz ho hp
      obtain ⟨hn, hh⟩ := rest y hy
      obtain ⟨hn', hh'⟩ := rest z hz
      have h := lt y hy
      have h' := lt z hz
      exact unique_old w hx hh hh' h h' hn hn'
        (range _ (by omega) (by omega)) (range _ (by omega) (by omega)) ho hp
    have v := count_groups F ys g _ (List.pairwise_cons.mp ord).2 lim exc
    rw [List.length_cons]
    cases h : F.length with
    | zero => rw [h, Nat.zero_mul] at v; simp [B]; omega
    | succ d => rw [h, Nat.succ_sub_one] at v; rw [B]; omega
termination_by F.length
decreasing_by
  rw [List.length_erase_of_mem hi]
  have : F.length > 0 := List.length_pos_of_mem hi
  omega

#print axioms WS62.old_eq
#print axioms WS62.unique_old
#print axioms WS62.part_split
#print axioms WS62.count_groups
#print axioms WS62.extend
#print axioms WS62.capacity
end WS62
