import Fixed257LinearArithmetic
import Mathlib
set_option maxRecDepth 8192
namespace Ceiling257Lift

theorem expansion {M A s : ℕ} (power : 2^s=1+M*A) (dv : 257∣M) (k : ℕ) :
    ∃ w : ℕ, 2^(k*s)=1+M*(k*A+257*w) := by
  obtain ⟨u,hu⟩ := dv
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w+u*(k*A+257*w)*A,?_⟩
    rw [Nat.succ_mul,pow_add,hw,power,hu]
    ring

/-- If the lifted period has exact 257-valuation, a multiple of 257
occurs among the ceilings in every block of length 257*s. -/
theorem recurring {M A s : ℕ} (large : 1<M) (sp : 0<s)
    (power : 2^s=1+M*A) (dv : 257∣M) (unit : ¬257∣A) (lo : ℕ) :
    ∃ h : ℕ, lo≤h ∧ h<lo+257*s ∧ 257∣2^h/M+1 := by
  have hz : Nat.Prime 257 := by norm_num
  have co := (Nat.Prime.coprime_iff_not_dvd hz).mpr unit
  have ferm := Nat.ModEq.pow_totient co.symm
  have tot : Nat.totient 257=256 := Nat.totient_prime hz
  rw [tot] at ferm
  let r := (256*A^255)%257
  have rr : r*A ≡ 256 [MOD 257] := by
    have reduce : r ≡ 256*A^255 [MOD 257] := Nat.mod_modEq _ _
    apply (reduce.mul_right A).trans
    rw [Nat.mul_assoc,←pow_succ]
    simpa using ferm.mul_left 256
  let L := 257*s
  have lp : 0<L := Nat.mul_pos (by decide) sp
  let k := 257*(lo/L)+r
  let h := k*s
  have base : h=L*(lo/L)+r*s := by dsimp [h,k,L]; ring
  have phase : r*s<L := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) sp
  have dist := Nat.div_add_mod lo L
  have rem := Nat.mod_lt lo lp
  have hit (j : ℕ) (eq : j ≡ r [MOD 257]) : 257∣2^(j*s)/M+1 := by
    obtain ⟨w,hw⟩ := expansion power dv j
    have one : 1/M=0 := Nat.div_eq_of_lt large
    rw [hw,Nat.add_mul_div_left _ _ (by omega : 0<M),one,zero_add]
    have z := (((eq.mul_right A).trans rr).add_right 1)
    have clean : (j*A+257*w+1) ≡ 0 [MOD 257] := by
      change (j*A+257*w+1)%257=0
      simpa [Nat.add_mod,Nat.mul_mod] using (show (j*A+1)%257=0 from z)
    exact (Nat.modEq_zero_iff_dvd).mp clean
  have kr : k ≡ r [MOD 257] := by simp [k,Nat.ModEq,Nat.add_mod]
  by_cases after : lo≤h
  · exact ⟨h,after,by change h<lo+L; omega,hit k kr⟩
  · refine ⟨(k+257)*s,?_,?_,hit _ (by simpa [Nat.ModEq,Nat.add_mod] using kr)⟩
    all_goals rw [Nat.add_mul]; change _; dsimp only [L,h] at *; omega

#print axioms recurring
end Ceiling257Lift
namespace Fixed257PeriodWitness

/-- An odd denominator 257^(t+1) B supplies a linear period if neither
B nor its totient is divisible by 257. -/
theorem witness (t B : ℕ) (oddB : Odd B) (free : ¬257∣B)
    (freeTot : ¬257∣B.totient) :
    ∃ s A : ℕ, 0<s ∧ 257*s≤16*(257^(t+1)*B) ∧
      2^s=1+(257^(t+1)*B)*A ∧ ¬257∣A := by
  have hz : Nat.Prime 257 := by norm_num
  letI : Fact (Nat.Prime 257) := ⟨hz⟩
  let u := 257^t*B.totient
  let s := 16*u
  have bp := oddB.pos
  have tp := Nat.totient_pos.mpr bp
  have up : 0<u := Nat.mul_pos (by positivity) tp
  have sp : 0<s := Nat.mul_pos (by decide) up
  have ub : padicValNat 257 u=t := by
    dsimp [u]
    rw [padicValNat.mul (by positivity) tp.ne',padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd freeTot,Nat.add_zero]
  have lte := padicValNat.pow_sub_pow (p:=257) (x:=2^16) (y:=1)
    (by decide : Odd 257) (by decide) (by decide) (by decide) up.ne'
  have first : padicValNat 257 65535=1 := by
    rw [show 65535=257^1*255 by decide,padicValNat.mul (by decide) (by decide),
      padicValNat.prime_pow,padicValNat.eq_zero_of_not_dvd (by decide : ¬257∣255)]
  have exactVal : padicValNat 257 (2^s-1)=t+1 := by
    simpa [s,pow_mul,first,ub,Nat.add_comm] using lte
  have pp : 1<2^s := Nat.one_lt_pow sp.ne' (by decide)
  have nz : 2^s-1≠0 := by omega
  have d257 : 257^(t+1)∣2^s-1 := (padicValNat_dvd_iff_le nz).mpr exactVal.ge
  have euler := Nat.ModEq.pow_totient oddB.coprime_two_left
  have eq : 2^s ≡ 1 [MOD B] := by
    have sep : s=B.totient*(16*257^t) := by dsimp [s,u]; ring
    rw [sep,pow_mul]
    simpa using euler.pow (16*257^t)
  have dB : B∣2^s-1 := (Nat.modEq_iff_dvd' pp.le).mp eq.symm
  have cop := ((hz.coprime_iff_not_dvd.mpr free).pow_left (t+1))
  obtain ⟨A,prod⟩ := cop.mul_dvd_of_dvd_of_dvd d257 dB
  refine ⟨s,A,sp,?_,by omega,?_⟩
  · dsimp [s,u]
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left (257^t) (Nat.totient_le B)]
  · intro dv
    obtain ⟨k,hk⟩ := dv
    have more : 257^(t+1+1)∣2^s-1 := by
      refine ⟨B*k,?_⟩
      rw [prod,hk,pow_succ (n:=t+1)]
      ring
    have := (padicValNat_dvd_iff_le nz).mp more
    omega

#print axioms witness
end Fixed257PeriodWitness

namespace Fixed257LinearSpine
open Fixed257LinearArithmetic

theorem hits_of_totient {e B : ℕ} (oddB : Odd B) (free : ¬257∣B.totient) :
    Hits (257^e*B) := by
  have hz : Nat.Prime 257 := by norm_num
  intro M divM dv lo
  have nz : M≠0 := by
    intro eq
    rw [eq,zero_dvd_iff] at divM
    exact (Nat.mul_pos (by positivity) oddB.pos).ne' divM
  obtain ⟨v,A,freeA,mEq⟩ := Nat.exists_eq_pow_mul_and_not_dvd nz 257 (by decide)
  cases v with
  | zero => simp only [pow_zero,one_mul] at mEq; exact (freeA (mEq ▸ dv)).elim
  | succ t =>
    have divides : A∣257^e*B := (dvd_mul_left _ _).trans (mEq ▸ divM)
    have co := (hz.coprime_iff_not_dvd.mpr freeA).symm.pow_right e
    have ab := co.dvd_of_dvd_mul_left divides
    have oddA := Odd.of_dvd_nat oddB ab
    obtain ⟨s,a,sp,small,eq,unit⟩ := Fixed257PeriodWitness.witness t A oddA freeA
      (fun v => free (v.trans (Nat.totient_dvd_of_dvd ab)))
    rw [←mEq] at small eq
    obtain ⟨h,lh,upper,hit⟩ := Ceiling257Lift.recurring
      (by have := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) dv; omega) sp eq dv unit lo
    exact ⟨h,lh,by omega,hit⟩

theorem linear_bound {p cost M N e B : ℕ} (path : LargestChildPathBound.Path p cost)
    (prime : p.Prime) (oddM : Odd M) (divM : 257∣M) (oddB : Odd B)
    (free : ¬257∣B.totient) (factor : M*cost=257^e*B) (initial : M*p=2^N+1) :
    N≤28*(257^e*B) := by
  have big := Nat.le_of_dvd oddM.pos divM
  apply Fixed257LinearArithmetic.root_bound path prime (by omega) oddM factor.le initial divM
  rw [factor]
  exact hits_of_totient oddB free

#print axioms linear_bound
end Fixed257LinearSpine
