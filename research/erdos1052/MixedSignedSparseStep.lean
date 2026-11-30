import BinaryEvenRadicalFork
import SingleLeaf255Rigidity
import Mathlib.Algebra.Polynomial.Taylor

/-! The signed residual update and the canonical ceil stage on an actual dyadic shift. -/
namespace MixedSignedSparseStep

theorem odd_denominator {M : ℕ} (odd : Odd M) (large : 1<M) (R : ℕ) :
    ¬(M:ℤ)∣(2:ℤ)^R := by
  intro h
  have dv : M∣2^R := by exact_mod_cast h
  have one := Nat.eq_one_of_dvd_coprimes (odd.coprime_two_right.pow_right R) (dvd_refl M) dv
  omega

/-- Suppose the current denominator has an odd factor other than one, as is true of
every path extracted from a fixed background cyclotomic value. -/
theorem noncollapse {M p D : ℤ} (R : ℕ) (oddFactor : ¬M∣(2:ℤ)^R)
    (shape : M*p=(2:ℤ)^R+D) : D+M≠0 := by
  intro h
  apply oddFactor
  refine ⟨p+1,?_⟩
  linear_combination -shape - h

/-- The signed sparse-offset argument works on any shift, regardless of how
many odd side factors are absorbed in the next denominator. -/
theorem step {M M' p q D : ℤ} {b R : ℕ} (shape : M*p=(2:ℤ)^R+D)
    (shift : M*(p+1)=(2:ℤ)^b*(M'*q))
    (nonzero : D+M≠0) (small : |D+M|<(2:ℤ)^R) :
    b<R ∧ (2:ℤ)^b*(M'*q-(2:ℤ)^(R-b))=D+M := by
  have total : (2:ℤ)^R+(D+M)=(2:ℤ)^b*(M'*q) := by linear_combination shift - shape
  have low : b<R := by
    by_contra! high
    have dv : (2:ℤ)^R∣(2:ℤ)^b*(M'*q) := dvd_mul_of_dvd_left (pow_dvd_pow _ high) _
    rw [←total] at dv
    exact nonzero (Int.eq_zero_of_abs_lt_dvd ((dvd_add_right (dvd_refl _)).mp dv) small)
  refine ⟨low,?_⟩
  have split : (2:ℤ)^R=(2:ℤ)^b*(2:ℤ)^(R-b) := by
    rw [←pow_add, show b+(R-b)=R by omega]
  rw [split] at total
  linear_combination -total

/-- One further step after the initial signed residual falls within one unit
of the current denominator gives a nonnegative residual bounded by the old
denominator, including when the denominator increases. -/
theorem canonical {M D D' : ℤ} {b : ℕ} (mp : 0<M) (bp : 0<b)
    (bound : |D|≤M+1) (shift : (2:ℤ)^b*D'=D+M) :
    0≤D' ∧ D'≤M := by
  obtain ⟨lo,hi⟩ := abs_le.mp bound
  have large : (2:ℤ)≤2^b := by
    exact_mod_cast (Nat.le_self_pow (by omega : b≠0) 2)
  constructor
  · by_contra! neg
    have n : D'≤-1 := by omega
    have m := mul_le_mul_of_nonneg_left n (show 0≤(2:ℤ)^b by positivity)
    simp only [mul_neg,mul_one] at m
    omega
  · by_contra! big
    have n : M+1≤D' := by omega
    have m := mul_le_mul_of_nonneg_right large (show 0≤D' by omega)
    omega

#print axioms noncollapse
#print axioms step
#print axioms canonical
end MixedSignedSparseStep
