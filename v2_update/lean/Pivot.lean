prelude
import Capacity

namespace WS62

-- A center may be inside the marked span and need not be a hit.
def Center (c : Nat → Nat) (k : Nat) (F : List Nat) (m : Nat → Nat) (s : Nat) : Prop :=
  ∀ i, i < k → i ∉ F →
    (m i < s ∧ c (s - m i) = i) ∨ (s < m i ∧ c (m i - s) = i)

theorem old_at_center {c m : Nat → Nat} {N k s y : Nat} {F : List Nat}
    (w : Weak c N) (hs : Center c k F m s) (hy : Hit c k F m y)
    (h : s < y) (hn : y ≤ N) (hi : c (y-s) < k) (ho : c (y-s) ∉ F) :
    (m (c (y-s)) < s ∧ y + m (c (y-s)) = s+s) ∨
    (s < m (c (y-s)) ∧ y + s = m (c (y-s)) + m (c (y-s))) := by
  obtain ⟨hp, hc⟩ := hy _ hi ho
  rcases hs _ hi ho with ⟨hl,e⟩ | ⟨hr,e⟩
  · have t : s - m (c (y-s)) + (y-s) = y - m (c (y-s)) := by omega
    have eq := w (s - m (c (y-s))) (y-s) (by omega) (by omega) (by omega)
      (by rw [t, hc, e]) (by rw [t, hc])
    exact Or.inl ⟨hl,by omega⟩
  · have t : m (c (y-s)) - s + (y-m (c (y-s))) = y-s := by omega
    have eq := w (m (c (y-s)) - s) (y-m (c (y-s))) (by omega) (by omega)
      (by omega) (by rw [t, e]) (by rw [t, hc])
    exact Or.inr ⟨hr,by omega⟩

theorem center_left_unique {c m : Nat → Nat} {N k s y z : Nat} {F : List Nat}
    (w : Weak c N) (hs : Center c k F m s) (hy : Hit c k F m y) (hz : Hit c k F m z)
    (h : s < y) (h' : s < z) (hn : y ≤ N) (hn' : z ≤ N)
    (hi : c (y-s) < k) (hj : c (z-s) < k) (ho : c (y-s) ∉ F) (hp : c (z-s) ∉ F)
    (hl : m (c (y-s)) < s) (hl' : m (c (z-s)) < s) : y = z := by
  have t : y + m (c (y-s)) = s+s := by
    have v := old_at_center w hs hy h hn hi ho
    omega
  have u : z + m (c (z-s)) = s+s := by
    have v := old_at_center w hs hz h' hn' hj hp
    omega
  have v : y - m (c (z-s)) = z - m (c (y-s)) := by omega
  have e : c (z-s) = c (y-s) :=
    (hy _ hj hp).2.symm.trans ((congrArg c v).trans (hz _ hi ho).2)
  rw [e] at u
  omega

-- Joint tail search. A lower ledger is monotone in the color counts,
-- the unspent deficit and the witness counts at a chosen maximizing deadline.
theorem repair {base fee d tail d' tail' fee' : Nat}
    (over : d + tail < base + fee) (feasible : base + fee' ≤ d' + tail') :
    d < d' ∨ tail < tail' ∨ fee' < fee := by omega

theorem pair_repair {v p u u' cost cost' : Nat}
    (active : cost + p + u = v) (valid : v ≤ cost' + p + u')
    (reduced : cost' < cost) : u < u' := by omega

#print axioms WS62.old_at_center
#print axioms WS62.center_left_unique
#print axioms WS62.repair
#print axioms WS62.pair_repair
end WS62
