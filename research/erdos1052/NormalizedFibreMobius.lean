import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace FibreEnvelope
open Finset ArithmeticFunction

/-- Normalize the factorization of every divisor layer of X^m+1 and invert
on divisors. The result is directly in the small parameter 1/X. -/
theorem normalized_fibre {X : ℚ} (positive : 0<X) {m : ℕ} (hm : 0<m)
    (F : ℕ → ℚ) (nz : ∀d,0<d → F d≠0)
    (layers : ∀d,0<d → d∣m → (∏t∈d.divisors,F t)=X^d+1) :
    F m/X^m.totient =
      ∏t∈m.divisors,(1+(1/X)^t)^ArithmeticFunction.moebius (m/t) := by
  let norm (t : ℕ) := F t/X^t.totient
  let mass (t : ℕ) := 1+(1/X)^t
  let S : Set ℕ := {d | d∣m}
  have down (a b : ℕ) (div : a∣b) (inS : b∈S) : a∈S := div.trans inS
  have good (d : ℕ) (hd : 0<d) (inS : d∈S) :
      (∏t∈d.divisors,norm t)=mass d := by
    dsimp only [norm,mass]
    rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,Nat.sum_totient,layers d hd inS]
    rw [div_pow,one_pow]
    field_simp [positive.ne']
  have fnz (t : ℕ) (ht : 0<t) : norm t≠0 := div_ne_zero (nz t ht) (pow_ne_zero _ positive.ne')
  have mnz (t : ℕ) (_ : 0<t) : mass t≠0 := by dsimp [mass]; positivity
  have eq := (prod_eq_iff_prod_pow_moebius_eq_on_of_nonzero S down fnz mnz).mp good m hm (dvd_refl m)
  rw [Nat.prod_divisorsAntidiagonal' (fun i j => mass j ^ ArithmeticFunction.moebius i)] at eq
  exact eq.symm

#print axioms normalized_fibre
end FibreEnvelope
