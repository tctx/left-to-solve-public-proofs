import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Field.ZMod
namespace OrderRootTransfer
/-- In odd prime characteristic the exponents giving -1 are exactly
those whose double, but not themselves, is divisible by the order. -/
theorem divisibility_test {p z e : ℕ} (prime : p.Prime) (p2 : p≠2) :
    p∣z^e+1 ↔ orderOf (z : ZMod p)∣2*e ∧ ¬ orderOf (z : ZMod p)∣e := by
  letI : Fact p.Prime := ⟨prime⟩
  have nz : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact p2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp this)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add,Nat.cast_pow,Nat.cast_one,
    orderOf_dvd_iff_pow_eq_one,orderOf_dvd_iff_pow_eq_one,Nat.mul_comm 2 e,pow_mul,sq_eq_one_iff]
  constructor
  · intro sum
    have neg : (z:ZMod p)^e= -1 := eq_neg_of_add_eq_zero_left sum
    exact ⟨Or.inr neg,fun one => nz (by rw [one] at sum; simpa only [one_add_one_eq_two] using sum)⟩
  · rintro ⟨h,ne⟩
    rw [h.resolve_left ne,neg_add_cancel]
/-- If the two multiplicative orders have odd integral ratio, a root
at the larger order forces a root at the smaller order. -/
theorem transfer {p r z e k : ℕ} (pp : p.Prime) (p2 : p≠2) (rp : r.Prime) (r2 : r≠2)
    (odd : Odd k) (eq : orderOf (z:ZMod p)=orderOf (z:ZMod r)*k) :
    p∣z^e+1 → r∣z^e+1 := by
  intro dvd
  obtain ⟨yes,no⟩ := (divisibility_test pp p2).mp dvd
  rw [eq] at yes no
  apply (divisibility_test rp r2).mpr
  refine ⟨(dvd_mul_right _ _).trans yes,?_⟩
  rintro ⟨h,rfl⟩
  by_cases zero : orderOf (z:ZMod r)=0
  · simp [zero] at no
  have rearrange : orderOf (z:ZMod r)*k ∣ orderOf (z:ZMod r)*(2*h) := by
    simpa only [mul_left_comm 2 (orderOf (z:ZMod r))] using yes
  have div := Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero zero) rearrange
  exact no (Nat.mul_dvd_mul_left _ ((Nat.coprime_two_right.mpr odd).dvd_of_dvd_mul_left div))
#print axioms transfer
end OrderRootTransfer
