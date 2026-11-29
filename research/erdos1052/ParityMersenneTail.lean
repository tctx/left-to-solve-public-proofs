import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic

/-!
A Mersenne prime greater than 3 has odd exponent. Successive values of
the shifted prime p + 1 therefore increase by a factor of at least four.
The resulting product estimate applies to every finite subset.
-/

namespace ParityMersenneTail

open Finset

private def factor (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)
private def envelope (a : ℕ) : ℚ := (3 * (a : ℚ) + 3) / (3 * (a : ℚ) - 5)

private theorem four_gap (Q : Finset ℕ) (a : ℕ) (ha : 4 ≤ a)
    (lower : ∀ q ∈ Q, a ≤ q)
    (gap : ∀ q ∈ Q, ∀ r ∈ Q, q < r → 4*q+3 ≤ r) :
    (∏ q ∈ Q, factor q) ≤ envelope a := by
  induction Q using Finset.strongInductionOn generalizing a with | _ Q ih
  rcases Q.eq_empty_or_nonempty with rfl | non
  · simp only [prod_empty, envelope]
    have h : (4 : ℚ) ≤ a := by exact_mod_cast ha
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  let q := Q.min' non
  have hq : q ∈ Q := Q.min'_mem non
  have haq := lower q hq
  have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
  have hq' : (a : ℚ) ≤ q := by exact_mod_cast haq
  have step : ∀ r ∈ Q.erase q, 4*q+3 ≤ r := by
    intro r hr
    have mem := (mem_erase.mp hr).2
    exact gap q hq r mem (lt_of_le_of_ne (Q.min'_le r mem) (mem_erase.mp hr).1.symm)
  have tail := ih (Q.erase q) (erase_ssubset hq) (4*q+3) (by omega) step
    (fun x hx y hy => gap x (mem_erase.mp hx).2 y (mem_erase.mp hy).2)
  have hpos : 0 ≤ factor q := div_nonneg (by linarith) (by linarith)
  rw [← mul_prod_erase Q factor hq]
  refine (mul_le_mul_of_nonneg_left tail hpos).trans ?_
  calc
    factor q * envelope (4*q+3) ≤ envelope q := by
      unfold factor envelope
      push_cast
      rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
      nlinarith
    _ ≤ envelope a := by
      unfold envelope
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith

/-- Tail bound for any cutoff a ≥ 4, with no restriction on the set's size. -/
theorem mersenne_tail (Q : Finset ℕ) (a : ℕ) (ha : 4 ≤ a) (lower : ∀ p ∈ Q, a ≤ p)
    (prime : ∀ p ∈ Q, p.Prime) (shape : ∀ p ∈ Q, ∃ b : ℕ, p+1 = 2^b) :
    (∏ p ∈ Q, (((p : ℚ)+1)/((p : ℚ)-1))) ≤ (3*(a : ℚ)+3)/(3*(a : ℚ)-5) := by
  apply four_gap Q a ha lower
  have exponent {p k : ℕ} (hp : p ∈ Q) (hk : p+1=2^k) : Odd k := by
    have large := lower p hp
    have k1 : k ≠ 1 := by rintro rfl; norm_num at hk; omega
    have k2 : k ≠ 2 := by rintro rfl; norm_num at hk; omega
    have kp := (Nat.prime_of_pow_sub_one_prime k1
      (show (2^k-1).Prime by rw [←hk]; simpa using prime p hp)).2
    exact kp.odd_of_ne_two k2
  intro p hp r hr lt
  obtain ⟨i,hi⟩ := shape p hp
  obtain ⟨j,hj⟩ := shape r hr
  have ij : i<j := by
    by_contra! rev
    have := Nat.pow_le_pow_right (by decide : 0<2) rev
    omega
  have oi := Nat.odd_iff.mp (exponent hp hi)
  have oj := Nat.odd_iff.mp (exponent hr hj)
  have jump := Nat.pow_le_pow_right (by decide : 0<2) (show i+2 ≤ j by omega)
  rw [pow_add] at jump
  norm_num at jump
  omega

/-- Numerical coefficient for the tail beginning at the Mersenne prime 2^17−1. -/
theorem tail_131071 (Q : Finset ℕ) (lower : ∀ p ∈ Q, 131071 ≤ p)
    (prime : ∀ p ∈ Q, p.Prime) (shape : ∀ p ∈ Q, ∃ b : ℕ, p+1 = 2^b) :
    (∏ p ∈ Q, (((p : ℚ)+1)/((p : ℚ)-1))) ≤ 49152/49151 := by
  exact (mersenne_tail Q 131071 (by decide) lower prime shape).trans (by norm_num)

theorem comparison : (49152 : ℚ)/49151 < 32768/32767 := by norm_num

#print axioms mersenne_tail
#print axioms tail_131071
#print axioms comparison

end ParityMersenneTail
