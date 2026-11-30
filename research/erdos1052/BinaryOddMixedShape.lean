import BinaryEvenRadicalFork
import SingleLeaf255Rigidity
import Mathlib.Algebra.Polynomial.Taylor

/-! Necessary early 257 charge in the one-leaf case of a binary divisor with negative radical sign. -/
namespace BinaryOddMixedNecessary
open Finset LargestChildForest BinaryFibreFactorization ArithmeticFunction Polynomial
open private BinaryEvenRadicalFork.odd_form from BinaryEvenRadicalFork

private def cubicUnit {R : Type*} [CommRing R] (b : R) (nil : b^3=0) : Rˣ :=
  ⟨1+b,1-b+b^2,by linear_combination nil,by linear_combination nil⟩

private theorem sumPowers {R ι : Type*} [CommRing R] (S : Finset ι) (f : ι→ℤ) (u : Rˣ) :
    (∏i∈S,((u^(f i):Rˣ):R))=((u^(∑i∈S,f i):Rˣ):R) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih => simp only [prod_insert hx,sum_insert hx,zpow_add,Units.val_mul,ih]

private theorem cubic {R : Type*} [CommRing R] {b : ℕ} (hb : 1<b) (nil : (b:R)^3=0)
    {d : ℕ} (odd : Odd d) : (fibre b d:R)=((cubicUnit (b:R) nil ^ moebius d:Rˣ):R) := by
  classical
  let u := cubicUnit (b:R) nil
  change (fibre b d:R)=((u^moebius d:Rˣ):R)
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases one : d=1
    · subst d
      simp [fibre_one hb,u,cubicUnit,add_comm]
    have pos : 0<d := odd.pos
    have low : 3≤d := by obtain ⟨h,hh⟩:=odd;clear * - one hh;omega
    have vanish : (b:R)^d=0 := by
      rw [show d=3+(d-3) by clear * - low;omega,pow_add,nil,zero_mul]
    have fullF : (∏i∈d.divisors,(fibre b i:R))=1 := by
      have h := congrArg (Nat.cast (R:=R)) (product_fibres hb odd)
      push_cast at h
      simpa only [vanish,zero_add] using h.symm
    have zero : (∑i∈d.divisors,moebius i)=0 := by
      rw [←coe_zeta_mul_apply,coe_zeta_mul_moebius,one_apply_ne one]
    have fullU : (∏i∈d.divisors,((u^moebius i:Rˣ):R))=1 := by
      rw [sumPowers,zero,zpow_zero,Units.val_one]
    let S := d.divisors.erase d
    have self : d∈d.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,pos.ne'⟩
    have eq : (∏i∈S,(fibre b i:R))=∏i∈S,((u^moebius i:Rˣ):R) := by
      apply prod_congr rfl
      intro i hi
      obtain ⟨ne,mem⟩ := mem_erase.mp hi
      have dv := Nat.dvd_of_mem_divisors mem
      exact ih i (lt_of_le_of_ne (Nat.le_of_dvd pos dv) ne) (Odd.of_dvd_nat odd dv)
    have left : (∏i∈S,((u^moebius i:Rˣ):R))*(fibre b d:R)=1 := by
      rw [←eq];exact (prod_erase_mul _ _ self).trans fullF
    have right : (∏i∈S,((u^moebius i:Rˣ):R))*((u^moebius d:Rˣ):R)=1 :=
      (prod_erase_mul _ _ self).trans fullU
    calc
      (fibre b d:R)=(fibre b d:R)*1 := by simp
      _=(fibre b d:R)*((∏i∈S,((u^moebius i:Rˣ):R))*((u^moebius d:Rˣ):R)) := by rw [right]
      _=((∏i∈S,((u^moebius i:Rˣ):R))*(fibre b d:R))*((u^moebius d:Rˣ):R) := by ring
      _=_ := by rw [left,one_mul]

theorem negative_shape {r B : ℕ} (mu : moebius r= -1) (odd : Odd r) (hb : 1<B) :
    ∃A K : ℕ, fibre B r=1+B*K ∧ K+1=B*A ∧ A%B=1 := by
  let F := fibre B r
  have cube : (B:ZMod (B^3))^3=0 := by simpa only [←Nat.cast_pow] using (ZMod.natCast_self (B^3))
  have congr := cubic hb cube odd
  rw [mu,zpow_neg_one] at congr
  change (F:ZMod (B^3))=1-(B:ZMod (B^3))+(B:ZMod (B^3))^2 at congr
  let M := 1+B*(B-1)
  have Mcast : (M:ZMod (B^3))=1-(B:ZMod (B^3))+(B:ZMod (B^3))^2 := by
    dsimp only [M];push_cast [Nat.cast_sub hb.le];ring
  have eq := (ZMod.natCast_eq_natCast_iff F M (B^3)).mp (congr.trans Mcast.symm)
  have small : M<B^3 := by
    dsimp only [M]
    have dec : B-1+1=B := Nat.sub_add_cancel hb.le
    nlinarith only [hb,dec,congrArg (B*·) dec,Nat.mul_le_mul_left (B*B) (show 2≤B by exact hb)]
  change F%(B^3)=M%(B^3) at eq
  rw [Nat.mod_eq_of_lt small] at eq
  have raw := Nat.mod_add_div F (B^3)
  rw [eq] at raw
  let A := 1+B*(F/(B^3))
  have ap : 0<A := by dsimp only [A];positivity
  have bp : 0<B*A := Nat.mul_pos (by exact lt_trans Nat.zero_lt_one hb) ap
  refine ⟨A,B*A-1,?_,Nat.sub_add_cancel bp,?_⟩
  · dsimp only [A,M] at raw ⊢
    have b1 : B-1+1=B := Nat.sub_add_cancel hb.le
    have ba : B*(1+B*(F/(B^3)))-1+1=B*(1+B*(F/(B^3))) := Nat.sub_add_cancel bp
    nlinarith only [raw,b1,ba,congrArg (B*·) b1,congrArg (B*·) ba]
  · simp [A,Nat.add_mod,Nat.mod_eq_of_lt hb]

#print axioms cubic
#print axioms negative_shape
end BinaryOddMixedNecessary
