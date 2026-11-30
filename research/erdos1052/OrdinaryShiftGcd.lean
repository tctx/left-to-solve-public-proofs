import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! A shift gcd with a squarefree support reads off its exact set of ordinary children. -/
namespace OrdinaryShiftGcd
open Finset

theorem factors (P : Finset ℕ) (z : ℕ) (prime : ∀p∈P,p.Prime) :
    z.gcd (∏p∈P,p)=∏p∈P.filter (fun w=>w∣z),p := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P fresh ih =>
    have pp := prime p (mem_insert_self ..)
    have rest (q) (hq:q∈P) := prime q (mem_insert_of_mem hq)
    have cop : p.Coprime (∏q∈P,q) := Nat.coprime_prod_right_iff.mpr
      (fun q hq=>(Nat.coprime_primes pp (rest q hq)).mpr (fun h=>fresh (h ▸ hq)))
    rw [prod_insert fresh,Nat.Coprime.gcd_mul z cop,ih rest]
    by_cases h : p∣z
    · rw [Nat.gcd_eq_right h]
      simp [filter_insert,h,fresh]
    · have hz := (pp.coprime_iff_not_dvd.mpr h).symm.gcd_eq_one
      simp [filter_insert,h,hz]

theorem coprime {P : Finset ℕ} (prime : ∀p∈P,p.Prime) {a b : ℕ}
    (separate : ∀q∈P,q∣a → ¬q∣b) :
    (a.gcd (∏p∈P,p)).Coprime (b.gcd (∏p∈P,p)) := by
  rw [factors P a prime,factors P b prime]
  refine Nat.coprime_prod_left_iff.mpr (fun p hp=>Nat.coprime_prod_right_iff.mpr (fun q hq=>?_))
  obtain ⟨pm,pd⟩ := mem_filter.mp hp
  obtain ⟨qm,qd⟩ := mem_filter.mp hq
  apply (Nat.coprime_primes (prime p pm) (prime q qm)).mpr
  rintro rfl
  exact separate p pm pd qd
#print axioms factors
#print axioms coprime
end OrdinaryShiftGcd
