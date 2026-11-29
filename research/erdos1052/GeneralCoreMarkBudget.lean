import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic

namespace GeneralCoreMarkBudget
open Finset

/-- Every noncoprime shift supplies a separate factor of the fixed odd core. -/
theorem power_le {P : Finset ℕ} {K K' a : ℕ} (pos : 0 < K) (odd : Odd K)
    (pr : ∀ p ∈ P, Nat.Prime p) (outside : ∀ p ∈ P, ¬p ∣ K)
    (balance : (2^a+1)*K'*(∏ p∈P, (p+1))=2^(a+1)*K*(∏ p∈P,p)) :
    2^(P.filter (fun p => ¬ Nat.Coprime K (p+1))).card ≤ K := by
  let M := P.filter (fun p => ¬ Nat.Coprime K (p+1))
  let F := fun p : ℕ => Nat.gcd K (p+1)
  let G := ∏ p ∈ M, F p
  have sub : M ⊆ P := Finset.filter_subset _ _
  have every (p : ℕ) (hp : p ∈ M) : 2 ≤ F p := by
    have notone : F p ≠ 1 := (Finset.mem_filter.mp hp).2
    have hpos : 0 < F p := Nat.gcd_pos_of_pos_left _ pos
    omega
  have lower : 2^M.card ≤ G := by
    simpa only [Finset.prod_const] using
      (Finset.prod_le_prod (fun (_ : ℕ) _ => Nat.zero_le 2) every)
  have shift : G ∣ ∏ p∈P, (p+1) :=
    (Finset.prod_dvd_prod_of_dvd (s:=M) F (fun p => p+1)
      (fun p _ => Nat.gcd_dvd_right K (p+1))).trans
      (Finset.prod_dvd_prod_of_subset M P (fun p => p+1) sub)
  have rhs := dvd_mul_of_dvd_right shift ((2^a+1)*K')
  rw [balance] at rhs
  have copProd : Nat.Coprime K (∏ p∈P,p) :=
    Nat.coprime_prod_right_iff.mpr fun p hp => ((pr p hp).coprime_iff_not_dvd.mpr (outside p hp)).symm
  have cop {b : ℕ} (h : Nat.Coprime K b) : Nat.Coprime G b :=
    Nat.coprime_prod_left_iff.mpr fun p _ => h.coprime_dvd_left (Nat.gcd_dvd_left K (p+1))
  have rhs' := (cop copProd).dvd_of_dvd_mul_right rhs
  have dk : G ∣ K := (cop ((Nat.coprime_two_right.mpr odd).pow_right (a+1))).dvd_of_dvd_mul_left rhs'
  exact lower.trans (Nat.le_of_dvd pos dk)

theorem card_lt {P : Finset ℕ} {K K' a : ℕ} (pos : 0 < K) (odd : Odd K)
    (pr : ∀ p ∈ P, Nat.Prime p) (outside : ∀ p ∈ P, ¬p ∣ K)
    (balance : (2^a+1)*K'*(∏ p∈P, (p+1))=2^(a+1)*K*(∏ p∈P,p)) :
    (P.filter (fun p => ¬ Nat.Coprime K (p+1))).card < K :=
  (Nat.lt_pow_self (by decide : 1<2)).trans_le (power_le pos odd pr outside balance)

#print axioms power_le
#print axioms card_lt

end GeneralCoreMarkBudget
