import K19CrossGap
import Mathlib.Tactic

namespace K19CrossGap

private theorem cast_distance (x y : ℕ) : (distance x y : ℚ)=|(x:ℚ)-y| := by
  unfold distance
  by_cases le : y≤x
  · rw [Nat.sub_eq_zero_of_le le,Nat.add_zero,Nat.cast_sub le,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast le))]
  · have lt := Nat.le_of_lt (Nat.lt_of_not_ge le)
    rw [Nat.sub_eq_zero_of_le lt,Nat.zero_add,Nat.cast_sub lt,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast lt))]
    ring

theorem fraction_gap {b c d h m n t : ℕ} (cop : c.Coprime b) (hc : 0<c) (hh : 0<h)
    (hn : 0<n) (ordinary : ¬c∣n) (weighted : b^t∣m) :
    (b:ℚ)^(min d t) / (n*(c:ℚ)^h) ≤ |(m:ℚ)/n-(b:ℚ)^d/(c:ℚ)^h| := by
  have nn : (0:ℚ)<n := by exact_mod_cast hn
  have cp : 0<(c:ℚ)^h := pow_pos (by exact_mod_cast hc) _
  have lower := gap (d:=d) cop hh ordinary weighted
  have cast : (b:ℚ)^min d t ≤ (distance (m*c^h) (n*b^d) : ℚ) := by exact_mod_cast lower
  rw [cast_distance] at cast
  push_cast at cast
  have diff : (m:ℚ)/n-(b:ℚ)^d/(c:ℚ)^h =
      (m*(c:ℚ)^h-n*(b:ℚ)^d)/(n*(c:ℚ)^h) := by field_simp
  rw [diff,abs_div,abs_of_pos (mul_pos nn cp)]
  exact div_le_div_of_nonneg_right cast (mul_pos nn cp).le

theorem necessary {b c d h m n t : ℕ} {δ : ℚ} (cop : c.Coprime b) (hc : 0<c) (hh : 0<h)
    (hn : 0<n) (ordinary : ¬c∣n) (weighted : b^t∣m)
    (near : |(m:ℚ)/n-(b:ℚ)^d/(c:ℚ)^h|<δ) :
    (b:ℚ)^min d t < δ*(n*(c:ℚ)^h) := by
  have low := fraction_gap (d:=d) cop hc hh hn ordinary weighted
  exact (div_lt_iff₀ (by positivity)).mp (low.trans_lt near)

#print axioms necessary
end K19CrossGap
