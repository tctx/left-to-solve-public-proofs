import PrimeRay1783Cut

/-! Singleton and merge lower bounds for roots immediately above a finite cut. -/
namespace K19MergeWeightTable

abbrev Witness := Nat × Nat × Nat
structure Row where
  q : Nat
  lower : Nat
  witnesses : List Witness

def cell (T : Nat) (r : Row) (k j : Nat) : Bool :=
  let p := 2^k * 257^j * r.q - 1
  decide (k = 0 ∨ p ≤ T ∨ r.lower ≤ p) ||
    r.witnesses.any fun w =>
      decide (w.1 = k ∧ w.2.1 = j ∧ 1 < w.2.2 ∧ w.2.2 < p ∧ p % w.2.2 = 0)

def good (T : Nat) (r : Row) : Bool :=
  decide (T+1 < r.lower ∧ r.lower ≤ 2*r.q*r.q-1 ∧ r.lower < 2^55*r.q ∧
    r.lower < 257^8*r.q) &&
    (List.range 55).all fun k => (List.range 8).all fun j => cell T r k j

theorem unary {T p k j : Nat} {r : Row} (ok : good T r = true)
    (eqn : p+1 = 2^k*257^j*r.q) (hk : 0 < k) (large : T < p)
    (prime : PrimeRay1783Cut.NoFactor p) : r.lower ≤ p := by
  by_cases direct : r.lower ≤ p
  · exact direct
  exfalso
  have below : p < r.lower := by omega
  obtain ⟨hbox, hgrid⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_, _, hK, hJ⟩ := of_decide_eq_true hbox
  have bk : k < 55 := by
    by_cases yes : k < 55
    · exact yes
    have h : 55 ≤ k := by omega
    have h1 := Nat.mul_le_mul_right r.q (Nat.pow_le_pow_right (by decide : 0<2) h)
    have h2 := Nat.mul_le_mul_right r.q
      (Nat.le_mul_of_pos_right (2^k) (Nat.pow_pos (by decide : 0<257) (n:=j)))
    omega
  have bj : j < 8 := by
    by_cases yes : j < 8
    · exact yes
    have h : 8 ≤ j := by omega
    have h1 := Nat.mul_le_mul_right r.q (Nat.pow_le_pow_right (by decide : 0<257) h)
    have h2 := Nat.mul_le_mul_right r.q
      (Nat.le_mul_of_pos_left (257^j) (Nat.pow_pos (by decide : 0<2) (n:=k)))
    omega
  have row := List.all_eq_true.mp hgrid k (List.mem_range.mpr bk)
  have hit := List.all_eq_true.mp row j (List.mem_range.mpr bj)
  have n : 2^k*257^j*r.q-1 = p := by omega
  rcases Bool.or_eq_true_iff.mp hit with h|h
  · have dis := of_decide_eq_true h
    simp only [n] at dis
    omega
  · obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h
    obtain ⟨_, _, lo, hi, dv⟩ := of_decide_eq_true hw
    rw [n] at hi dv
    exact prime _ lo hi dv

theorem multi {T p : Nat} {r : Row} (ok : good T r = true)
    (h : 2*r.q*r.q ≤ p+1) : r.lower ≤ p := by
  obtain ⟨hbox, _⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_, hb, _, _⟩ := of_decide_eq_true hbox
  omega

end K19MergeWeightTable
