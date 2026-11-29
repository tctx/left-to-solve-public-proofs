import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

namespace BinaryChargePairBudget
set_option maxRecDepth 4000
open Finset

/-- If a low charge forces every other charge above a billion, then the mean
charge of any family with two or more labels exceeds the low-charge cutoff. -/
theorem sum_indices {ι : Type*} [DecidableEq ι] (s : Finset ι) (j : ι → ℕ)
    (two : 2 ≤ s.card)
    (gap : ∀ x ∈ s, j x ≤ 16777216 → ∀ y ∈ s, y ≠ x → 1000000000 < j y) :
    s.card * 16777217 ≤ ∑ x ∈ s, j x := by
  classical
  by_cases low : ∃ x ∈ s, j x ≤ 16777216
  · obtain ⟨x,hx,hsmall⟩ := low
    have rest : ∀ y ∈ s.erase x, 1000000001 ≤ j y := by
      intro y hy
      exact gap x hx hsmall y (mem_of_mem_erase hy) (ne_of_mem_erase hy)
    have h := sum_le_sum rest
    simp only [sum_const, Nat.nsmul_eq_mul] at h
    have hcard := card_erase_add_one hx
    have hsum := sum_erase_add _ j hx
    have size : s.card ≤ (s.erase x).card * 2 := by omega
    calc
      s.card * 16777217 ≤ ((s.erase x).card * 2) * 16777217 := Nat.mul_le_mul_right _ size
      _ = (s.erase x).card * (2 * 16777217) := Nat.mul_assoc _ _ _
      _ ≤ (s.erase x).card * 1000000001 := Nat.mul_le_mul_left _ (by decide)
      _ ≤ ∑ y ∈ s.erase x, j y := h
      _ ≤ ∑ y ∈ s, j y := hsum ▸ Nat.le_add_right _ _
  · have rest : ∀ y ∈ s, 16777217 ≤ j y := by
      intro y hy
      have hn : ¬ j y ≤ 16777216 := fun h => low ⟨y,hy,h⟩
      omega
    simpa only [sum_const, Nat.nsmul_eq_mul] using sum_le_sum rest

#print axioms sum_indices
end BinaryChargePairBudget
