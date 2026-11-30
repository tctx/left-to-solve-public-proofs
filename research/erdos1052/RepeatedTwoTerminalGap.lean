import RepeatedUniformEnvelope

/-! Two primes of the terminal shape cannot comprise a whole odd-label cyclotomic fibre. -/
namespace RepeatedTwoTerminalGap
open BinaryFibreFactorization

theorem exclude {k d c f : ℕ} (odd : Odd d) (hc : 0<c) (hf : 0<f) :
    fibre (257^(2^k)) d ≠ (2*257^c-1)*(2*257^f-1) := by
  let b := 257^(2^k)
  have cap : 4≤b := (by decide : 4≤257).trans (Nat.le_pow (by positivity : 0<2^k))
  have pin := RepeatedUniformEnvelope.within_two_over_base cap odd
  have b4 : (4:ℚ)≤b := by exact_mod_cast cap
  have tiny : (2:ℚ)/b≤1/2 := (div_le_div_iff₀ (by linarith) (by norm_num)).2 (by linarith)
  obtain ⟨low,high⟩ := abs_le.mp (pin.trans tiny)
  have xp : 0<(b:ℚ)^d.totient := pow_pos (by linarith) _
  have lb := (le_div_iff₀ xp).mp (by linarith : (1/2:ℚ) ≤ (fibre b d:ℚ)/(b:ℚ)^d.totient)
  have ub := (div_le_iff₀ xp).mp (by linarith : (fibre b d:ℚ)/(b:ℚ)^d.totient ≤ 3/2)
  have small : b^d.totient≤2*fibre b d := by exact_mod_cast (by linarith : (b:ℚ)^d.totient ≤ 2*fibre b d)
  have big : 2*fibre b d≤3*b^d.totient := by exact_mod_cast (by linarith : 2*(fibre b d:ℚ) ≤ 3*(b:ℚ)^d.totient)
  have pc : 2 ≤ 257^c := (by decide : 2≤257).trans (Nat.le_pow hc)
  have pf : 2 ≤ 257^f := (by decide : 2≤257).trans (Nat.le_pow hf)
  intro eq
  change fibre b d = _ at eq
  rw [eq] at small big
  dsimp only [b] at small big
  rw [←pow_mul] at small big
  have lc : 3*257^c≤2*(2*257^c-1) := by omega
  have lf : 3*257^f≤2*(2*257^f-1) := by omega
  have sides := Nat.mul_le_mul lc lf
  have upc : 2*257^c-1≤2*257^c := Nat.sub_le _ _
  have upf : 2*257^f-1≤2*257^f := Nat.sub_le _ _
  have sides' := Nat.mul_le_mul upc upf
  have prodpos : 0<257^c*257^f := by positivity
  by_cases h : 2^k*d.totient≤c+f
  · have ord := Nat.pow_le_pow_right (by decide : 0<257) h
    rw [pow_add] at ord
    nlinarith only [sides,big,ord,prodpos]
  · have ord := Nat.pow_le_pow_right (by decide : 0<257) (show c+f+1≤2^k*d.totient by omega)
    rw [pow_succ,pow_add] at ord
    nlinarith only [sides',small,ord,prodpos]
#print axioms exclude
end RepeatedTwoTerminalGap
