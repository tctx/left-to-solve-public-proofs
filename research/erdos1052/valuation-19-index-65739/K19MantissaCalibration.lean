import Mantissa257
import Mathlib.Tactic.Positivity
namespace Mantissa257

/-- An interval entirely in the normalized range identifies the exact binary shift. -/
theorem log2_of_normalized {s d : ℕ} {v : Band} (hs : 0 < s) (h : contains s d v)
    (hlo : s ≤ v.lo) (hhi : v.hi < 2*s) : (257^d : ℕ).log2 = v.shift := by
  apply (Nat.log2_eq_iff (pow_ne_zero _ (by decide : (257 : ℕ) ≠ 0))).2
  constructor
  · apply Nat.le_of_mul_le_mul_right (c := s) _ hs
    exact (Nat.mul_comm _ s).le.trans ((Nat.mul_le_mul_right _ hlo).trans h.1)
  · apply Nat.lt_of_mul_lt_mul_right (a := s)
    calc
      257^d*s ≤ v.hi*2^v.shift := h.2
      _ < (2*s)*2^v.shift := Nat.mul_lt_mul_of_pos_right hhi (by positivity)
      _ = 2^(v.shift+1)*s := by rw [pow_succ]; ring

end Mantissa257
#print axioms Mantissa257.log2_of_normalized
