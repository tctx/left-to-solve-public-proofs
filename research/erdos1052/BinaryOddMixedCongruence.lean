import BinaryOddMixedShape
import BinaryOddMixedVertex

/-! The mandatory first 257 charge on an actual one-leaf odd-sign mixed fibre. -/
namespace BinaryOddMixedNecessary
open Finset LargestChildForest BinaryFibreFactorization ArithmeticFunction Polynomial
open private OddFibreResidues.cast_fibre OddFibreResidues.not_power from DivisorFibreLeafCensus

theorem value_at_minus_one {r : ℕ} (odd : Odd r) (big : 1<r)
    (notPow : ∀{p : ℕ},p.Prime→∀k : ℕ,p^k≠r) : (cyclotomic (2*r) ℤ).eval (-1)=1 := by
  have oddPrime : ¬2∣r := by obtain ⟨h,hh⟩:=odd;clear * - hh;omega
  have same := congrArg (fun f : ℤ[X]=>f.eval (-1))
    (cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two oddPrime ℤ)
  simp only [expand_eval,neg_one_sq,eval_mul,Nat.mul_comm r 2,eval_one_cyclotomic_not_prime_pow notPow] at same
  have r3 : 2<r := by obtain ⟨h,hh⟩:=odd;clear * - hh big;omega
  have a := cyclotomic_pos (by clear * - big;omega : 2<2*r) (-1:ℤ)
  have b := cyclotomic_pos r3 (-1:ℤ)
  nlinarith [mul_nonneg (by linarith : 0≤(cyclotomic (2*r) ℤ).eval (-1)-1)
    (by linarith : 0≤(cyclotomic r ℤ).eval (-1)-1)]

/-- The local one-leaf case requires eight powers of 257 in a prescribed
congruence on the actual cyclotomic value. -/
theorem mixed_charged {T P : Finset ℕ} {a e c r t : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (five : 5∈P) (nineteen : 19∈P) (sub : T⊆P)
    (todd : Odd t) (rodd : Odd r) (big : 1<r) (notPow : ∀{p : ℕ},p.Prime→∀k : ℕ,p^k≠r)
    (mu : moebius r= -1) (G : Forest T (fibre (256^t) r) c)
    (one : (T.filter (fun p=>children T p=∅)).card≤1) :
    (257^8 ∣ fibre (256^t) r-1+256^t+(256^t)^2) ∧ 9≤c := by
  let B := 256^t
  let L := 8*t
  let F := fibre B r
  have tp : 0<t := todd.pos
  have large : 1<B := Nat.one_lt_pow tp.ne' (by decide)
  have size : 8≤L := by dsimp [L];clear * - tp;omega
  have src : B=2^L := by dsimp [B,L];rw [pow_mul];rfl
  obtain ⟨A,K,shape,next,rem⟩ := negative_shape mu rodd large
  change F=1+B*K at shape
  have b257 : (B:ZMod 257)= -1 := by
    simp only [B,Nat.cast_pow,Nat.cast_ofNat,show (256:ZMod 257) = -1 by decide,todd.neg_one_pow]
  have b255 : (B:ZMod 255)=1 := by
    simp only [B,Nat.cast_pow,Nat.cast_ofNat,show (256:ZMod 255)=1 by decide,one_pow]
  have f257 : (F:ZMod 257)=1 := by
    rw [show F=fibre B r from rfl,OddFibreResidues.cast_fibre B r 257 large.le,b257]
    have h := cyclotomic.eval_apply (-1:ℤ) (2*r) (Int.castRingHom (ZMod 257))
    simpa only [value_at_minus_one rodd big notPow,Int.coe_castRingHom,Int.cast_neg,Int.cast_one] using h
  have f255 : (F:ZMod 255)=1 := by
    rw [show F=fibre B r from rfl,OddFibreResidues.cast_fibre B r 255 large.le,b255,
      eval_one_cyclotomic_not_prime_pow (OddFibreResidues.not_power big rodd)]
  have k257 : (K:ZMod 257)=0 := by
    have h := congrArg (Nat.cast (R:=ZMod 257)) shape
    push_cast at h
    rw [b257,f257] at h
    linear_combination h
  have a257 : ((A+1:ℕ):ZMod 257)=0 := by
    have h := congrArg (Nat.cast (R:=ZMod 257)) next
    push_cast at h ⊢
    rw [b257,k257] at h
    linear_combination h
  have k255 : (K:ZMod 255)=0 := by
    have h := congrArg (Nat.cast (R:=ZMod 255)) shape
    push_cast at h
    rw [b255,f255] at h
    linear_combination -h
  have a255 : (A:ZMod 255)=1 := by
    have h := congrArg (Nat.cast (R:=ZMod 255)) next
    push_cast at h
    rw [b255,k255] at h
    linear_combination -h
  have before : A%4=1 := by
    have four : 4∣B := src ▸ pow_dvd_pow 2 (by clear * - size;omega : 2≤L)
    change A%B=1 at rem
    calc
      A%4=(A%B)%4 := (Nat.mod_mod_of_dvd A four).symm
      _ = 1%4 := congrArg (·%4) rem
      _ = 1 := by decide
  have ap : 0<A := by clear * - rem;by_contra! non;rw [show A=0 by omega,Nat.zero_mod] at rem;omega
  have kp : 0<K := by
    have le := Nat.le_mul_of_pos_right B ap
    clear * - le next large
    omega
  have qualified := eight_charge pr balance five nineteen sub G size
    (by simpa only [←src] using shape) (by simpa only [←src] using next) kp
    ((ZMod.natCast_eq_zero_iff _ _).mp k257) ((ZMod.natCast_eq_zero_iff _ _).mp a257)
    before ((ZMod.natCast_eq_natCast_iff _ 1 _).mp (by simpa using a255)) one
  have link : F-1+B+B^2=B^2*(A+1) := by
    have cut : F-1=B*K := by clear * - shape;omega
    rw [cut]
    nlinarith only [congrArg (B*·) next]
  constructor
  · rw [show fibre (256^t) r-1+256^t+(256^t)^2= F-1+B+B^2 from rfl,link]
    exact dvd_mul_of_dvd_right qualified _
  · have inside := marked_vertex G size (by simpa only [←src] using shape)
        (by simpa only [←src] using next) kp ((ZMod.natCast_eq_zero_iff _ _).mp k257)
        ((ZMod.natCast_eq_zero_iff _ _).mp a257) (Nat.odd_iff.mpr (by clear * - before;omega)) one
    have ach : 8≤(A+1).factorization 257 :=
      ((by norm_num : Nat.Prime 257).pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp qualified
    have le := Finset.single_le_sum (f:=fun p:ℕ=>(p+1).factorization 257) (fun _ _=>Nat.zero_le _) inside
    have credit := G.charge
    clear * - ach le credit
    omega

theorem mixed_congruence {T P : Finset ℕ} {a e c r t : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (five : 5∈P) (nineteen : 19∈P) (sub : T⊆P)
    (todd : Odd t) (rodd : Odd r) (big : 1<r) (notPow : ∀{p : ℕ},p.Prime→∀k : ℕ,p^k≠r)
    (mu : moebius r= -1) (G : Forest T (fibre (256^t) r) c)
    (one : (T.filter (fun p=>children T p=∅)).card≤1) :
    257^8 ∣ fibre (256^t) r-1+256^t+(256^t)^2 :=
  (mixed_charged pr balance five nineteen sub todd rodd big notPow mu G one).1
#print axioms mixed_charged
#print axioms mixed_congruence
end BinaryOddMixedNecessary
