import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Field.Rat

namespace K19WholeWindow

/-- A single mass bound from complementary Euler windows, uniform in the center. -/
theorem lower {r δ m n : ℚ} (hr : 1≤r) (rr : r≤2) (hd : 0<δ) (tiny : δ<1)
    (lm : 2/r-δ<m) (ln : r-δ<n) : 2-3*δ<m*n := by
  have rp : 0<r := by linarith
  have inv : 1≤2/r := (le_div_iff₀ rp).mpr (by simpa using rr)
  have sum : r+2/r≤3 := by
    have q : 2/r≤3-r := (div_le_iff₀ rp).mpr (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr rr)])
    linarith
  have prod : (2/r)*r=2 := div_mul_cancel₀ _ rp.ne'
  have ab := mul_lt_mul_of_pos_right lm (by linarith : 0<r-δ)
  have bc := mul_lt_mul_of_pos_left ln (by linarith : 0<m)
  have scale := mul_le_mul_of_nonneg_right sum hd.le
  nlinarith [mul_pos hd hd]

#print axioms lower
end K19WholeWindow
