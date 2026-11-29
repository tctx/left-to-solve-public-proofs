import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Fixed257OddMass
/-- The normalization exponent of an uncharged negative-Möbius fibre is
forced to zero. Consequently the cyclotomic window is the Euler window. -/
theorem select_exponent {u M γ : ℚ} {b : ℤ} (upos : 0 < u) (small : u ≤ 1/256)
    (gp : 0 < γ) (mlo : 1 < M) (mhi : M < 2)
    (eq : M = (2:ℚ)^b/γ) (lo : 1+u-3*u^5 ≤ γ⁻¹) (hi : γ⁻¹ < 1+u) :
    b=0 ∧ 1+u-3*u^5 ≤ M ∧ M < 1+u := by
  have u4 : u^4 ≤ (1/256:ℚ)^4 := pow_le_pow_left₀ upos.le small _
  have gain : 0 < u*(1-3*u^4) := mul_pos upos (by norm_num at u4; linarith)
  have one : 1 < γ⁻¹ := by nlinarith only [gain,lo]
  have low : 1/2 < γ := by
    rw [← one_div] at hi
    have bound := (div_lt_iff₀ gp).mp hi
    nlinarith [mul_pos gp (show 0<1-u by linarith)]
  have high : γ < 1 := by
    rw [← one_div] at one
    have h := (lt_div_iff₀ gp).mp one
    linarith
  have cross := (eq_div_iff gp.ne').mp eq
  have b0 : b=0 := by
    rcases lt_trichotomy b 0 with h|h|h
    · have hpow := zpow_le_zpow_right₀ (a:=(2:ℚ)) (by norm_num) (show b ≤ -1 by omega)
      norm_num at hpow
      nlinarith [mul_pos gp (sub_pos.mpr mlo)]
    · exact h
    · have hpow := zpow_le_zpow_right₀ (a:=(2:ℚ)) (by norm_num) (show 1 ≤ b by omega)
      norm_num at hpow
      nlinarith [mul_pos gp (sub_pos.mpr mhi)]
  have value : M=γ⁻¹ := by simpa [b0] using eq
  exact ⟨b0,value ▸ lo,value ▸ hi⟩
#print axioms select_exponent
end Fixed257OddMass
