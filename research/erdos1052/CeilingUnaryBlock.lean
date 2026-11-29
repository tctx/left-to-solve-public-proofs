import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factors
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith

/-! A bounded odd-prime divisor recurs periodically among the binary
prefixes of the rational number 1/M. Far above the origin this forces
a break in every unary segment, independently of the primes on the segment. -/
namespace CeilingUnaryBlock

/-- For odd M>1 this is the ceiling of 2^h/M. -/
def binaryCeil (M h : ℕ) := 2^h / M + 1

theorem small_odd_divisor {M : ℕ} (large : 1<M) :
    ∃ h q : ℕ, q.Prime ∧ q≠2 ∧ q≤2*M ∧ q∣binaryCeil M h := by
  let h := Nat.clog 2 (M*M)
  have Ms : 1<M*M := by nlinarith
  have hp : 0<h := Nat.clog_pos (by decide) Ms
  have lower : M*M ≤ 2^h := Nat.le_pow_clog (by decide) _
  have prev : 2^h.pred < M*M := Nat.pow_pred_clog_lt_self (by decide) Ms
  have upper : 2^h < 2*M*M := by
    have id : h = h.pred+1 := (Nat.succ_pred_eq_of_pos hp).symm
    calc
      2^h = 2^h.pred*2 := by conv_lhs => rw [id,pow_succ]
      _ < _ := by nlinarith
  let C := binaryCeil M h
  have cLow : M<C := by
    change M<2^h / M+1
    have := (Nat.le_div_iff_mul_le (by omega : 0<M)).mpr lower
    omega
  have cHigh : C≤2*M := by
    change 2^h/M+1≤2*M
    have := (Nat.div_lt_iff_lt_mul (by omega : 0<M)).mpr upper
    omega
  have c_le_x : C≤2^h := by
    exact Nat.div_lt_self (pow_pos (by decide) _) large
  have notPow (u : ℕ) : C≠2^u := by
    intro eq
    have exp : u≤h := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (eq ▸ c_le_x)
    have dx : C∣2^h := eq ▸ pow_dvd_pow 2 exp
    have pos : 2^h<M*C := Nat.lt_mul_div_succ _ (by omega)
    have cap : M*C≤2^h+M := by
      have hdiv := Nat.mul_div_le (2^h) M
      change M*(2^h / M+1)≤2^h+M
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have gap := Nat.dvd_sub (dvd_mul_left C M) dx
    have := Nat.le_of_dvd (by omega : 0<M*C-2^h) gap
    omega
  by_contra! no
  have only {q : ℕ} (pr : q.Prime) (dv : q∣C) : q=2 := by
    by_contra ne
    exact no h q pr ne ((Nat.le_of_dvd (by omega : 0<C) dv).trans cHigh) dv
  exact notPow _ (Nat.eq_prime_pow_of_unique_prime_dvd (by omega : C≠0) only)

/-- Each interval of 2M² consecutive integer heights contains a prefix
divisible by the same odd prime at most 2M. -/
theorem recurring_small_prime {M : ℕ} (large : 1<M) (oddM : Odd M) :
    ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≤2*M ∧
      ∀ lo : ℕ, ∃ h, lo≤h ∧ h<lo+2*M*M ∧ q∣binaryCeil M h := by
  obtain ⟨r,q,pr,ne,small,hit⟩ := small_odd_divisor large
  refine ⟨q,pr,ne,small,?_⟩
  let L := (M*q).totient
  have pos : 0<L := Nat.totient_pos.mpr (Nat.mul_pos (by omega) pr.pos)
  have cap : L≤2*M*M := (Nat.totient_le _).trans (by nlinarith [Nat.mul_le_mul_left M small])
  have co : Nat.Coprime 2 (M*q) := (oddM.mul (pr.eq_two_or_odd'.resolve_left ne)).coprime_two_left
  have unit : 2^L ≡ 1 [MOD M*q] := Nat.ModEq.pow_totient co
  have cut (h : ℕ) : 2^h ≡ 2^(h%L) [MOD M*q] := by
    nth_rw 1 [←Nat.div_add_mod h L]
    rw [pow_add,pow_mul]
    simpa only [one_pow,one_mul] using ((unit.pow (h/L)).mul_right (2^(h%L)))
  have transfer {h : ℕ} (res : h%L=r%L) : q∣binaryCeil M h := by
    have eq : 2^h ≡ 2^r [MOD M*q] := (cut h).trans (res ▸ (cut r).symm)
    have div : 2^h/M ≡ 2^r/M [MOD q] := by
      change 2^h/M%q=2^r/M%q
      rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self]
      exact congrArg (fun a : ℕ => a/M) eq
    exact ((div.add_right 1).dvd_iff dvd_rfl).mpr hit
  intro lo
  let x := L*(lo/L)+r%L
  have rem : x%L=r%L := by simp [x,Nat.add_mod]
  have dist := Nat.div_add_mod lo L
  have loRem := Nat.mod_lt lo pos
  have rRem := Nat.mod_lt r pos
  by_cases h : lo≤x
  · exact ⟨x,h,by dsimp [x]; omega,transfer rem⟩
  · exact ⟨x+L,by dsimp [x]; omega,by omega,transfer (by simpa using rem)⟩

/-- Every interior integer height between successive path primes is a
dyadic multiple of the lower prime. This general arithmetic version
allows that dyadic multiple to be supplied as C. -/
theorem interpolate {M h k C : ℕ} (hk : 0<k) (hc : 0<C)
    (step : binaryCeil M (h+k)+1 = 2^k*C) : binaryCeil M h=C := by
  let A := 2^(h+k)/M
  have high : A+2=2^k*C := step
  have two : 2≤2^k := by
    change 2^1≤2^k
    exact Nat.pow_le_pow_right (by decide) hk
  have one : C-1+1=C := by omega
  have low : (C-1)*2^k+2^k=2^k*C := by
    calc
      (C-1)*2^k+2^k = (C-1+1)*2^k := by rw [Nat.add_mul,Nat.one_mul]
      _ = _ := by rw [one,Nat.mul_comm]
  have div : A/2^k=C-1 := Nat.div_eq_of_lt_le (by omega) (by rw [one,Nat.mul_comm]; omega)
  have scale : A/2^k=2^h/M := by
    dsimp [A]
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm M, ←Nat.div_div_eq_div_mul,
      pow_add, Nat.mul_div_cancel _ (by omega : 0<2^k)]
  unfold binaryCeil
  omega

/-- A segment all of whose prefixes are primes greater than 2M after
removing powers of two has fewer than 2M² integer heights. -/
theorem span_lt {M lo hi : ℕ} (large : 1<M) (oddM : Odd M)
    (good : ∀ h, lo≤h → h≤hi → ∃ p j : ℕ, p.Prime ∧ 2*M<p ∧ binaryCeil M h=2^j*p) :
    hi<lo+2*M*M := by
  obtain ⟨q,pr,ne,small,recurs⟩ := recurring_small_prime large oddM
  obtain ⟨h,low,high,dv⟩ := recurs lo
  by_contra! bad
  obtain ⟨p,j,pp,big,eq⟩ := good h low (by omega)
  rw [eq] at dv
  rcases pr.dvd_mul.mp dv with two | right
  · exact ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow two))
  · have := (Nat.prime_dvd_prime_iff_eq pr pp).mp right
    omega

#print axioms small_odd_divisor
#print axioms recurring_small_prime
#print axioms interpolate
#print axioms span_lt
end CeilingUnaryBlock
