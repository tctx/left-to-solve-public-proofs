import K19WholeWindow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ByContra

namespace K19WholeWindow

private theorem large_denominator {E A B δ : ℚ} (ep : 0<E) (ap : 0<A) (bp : 0<B)
    (dp : 0<δ) (lower : 2-3*δ<E) (bal : E*(1+1/A)*(1+1/B)=2) :
    2<3*δ*(A+1) := by
  have factor : 1<1+1/B := by linarith [one_div_pos.mpr bp]
  have ab : 0<E*(1+1/A) := mul_pos ep (by linarith [one_div_pos.mpr ap])
  have tmp := mul_lt_mul_of_pos_left factor ab
  rw [mul_one,bal] at tmp
  have lt : E/A<3*δ := by
    rw [mul_add,mul_one,←div_eq_mul_one_div] at tmp
    linarith
  have le := (div_lt_iff₀ ap).mp lt
  linarith [show 3*δ*(A+1)=3*δ*A+3*δ by ring]

theorem minimum_exponents {a e : ℕ} {E : ℚ} (ep : 0<E)
    (low : 2-3*((1:ℚ)/2^80)<E)
    (bal : E*(1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)=2) : 80≤a ∧ 10≤e := by
  have A := large_denominator ep (by positivity) (by positivity) (by positivity) low bal
  have swap : E*(1+1/(257:ℚ)^e)*(1+1/(2:ℚ)^a)=2 := by
    calc
      _ = E*(1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e) := by ring
      _ = 2 := bal
  have B := large_denominator ep (by positivity) (by positivity) (by positivity) low swap
  constructor
  · by_contra! h
    have le : (2:ℚ)^a≤2^79 := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at A le
    linarith
  · by_contra! h
    have le : (257:ℚ)^e≤257^9 := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at B le
    linarith
#print axioms minimum_exponents
end K19WholeWindow
