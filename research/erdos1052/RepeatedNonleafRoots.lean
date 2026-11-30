import MovingPrimeFibres
import Mathlib.NumberTheory.Fermat

/-! A squarefree part of a repeated Fermat-type source cannot consist
entirely of ordinary terminal primes once it exceeds the dyadic comparison
integer. This applies to the entire base and every prime-power fibre. -/
namespace RepeatedNonleafRoots
open private MixedCyclotomicEleven.expand_value MixedCyclotomicEleven.two from MixedCyclotomicValue
open Finset LargestChildForest BinaryFibreFactorization UniqueFactorizationMonoid

private theorem product_dvd {S : Finset ℕ} {D : ℕ} (prime : ∀p∈S,p.Prime)
    (each : ∀p∈S,p∣D) : (∏p∈S,p)∣D := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S away ih =>
    have pr := prime p (mem_insert_self ..)
    have rest := fun q (h : q∈S)=>prime q (mem_insert_of_mem h)
    have cop : p.Coprime (∏q∈S,q) := pr.coprime_iff_not_dvd.mpr (by
      intro h
      obtain ⟨q,hq,dv⟩ := (pr.prime.dvd_finsetProd_iff id).mp h
      have eq := (Nat.prime_dvd_prime_iff_eq pr (rest q hq)).mp dv
      exact away (eq ▸ hq))
    rw [prod_insert away]
    exact cop.mul_dvd_of_dvd_of_dvd (each p (mem_insert_self ..))
      (ih rest (fun q h=>each q (mem_insert_of_mem h)))

theorem root_size {p k d : ℕ} (pp : p.Prime) (p2 : p≠2) (src : p∣257^(2^k*d)+1) :
    2^(k+1)<p ∧ p≡1 [MOD 2^(k+1)] := by
  have hs : p∣(257^d)^(2^k)+1 := by rwa [←pow_mul,Nat.mul_comm d]
  obtain ⟨t,h⟩ := Nat.pow_pow_add_primeFactors_one_lt pp p2 hs
  have tp : 0<t := by
    by_contra! hz
    have := pp.two_le
    rw [show t=0 by omega,zero_mul] at h
    omega
  have low := Nat.le_mul_of_pos_left (2^(k+1)) tp
  refine ⟨by omega,?_⟩
  rw [h]
  simp [Nat.ModEq,Nat.add_mod]

private theorem leaf_div {P : Finset ℕ} {B E p k d : ℕ} (G : Forest P B E) (hk : 1≤k)
    (mem : p∈P) (leaf : children P p=∅) (src : p∣257^(2^k*d)+1) :
    p∣2^(2*(2^k*d))-1 := by
  obtain ⟨pp,p2,_⟩ := G.ordinary p mem
  have r := (root_size pp p2 src).2.of_dvd (show 4∣2^(k+1) from pow_dvd_pow 2 (by omega : 2≤k+1))
  have mod4 : p%4=1 := r
  have val : (p+1).factorization 2=1 := by
    have lo : 1≤(p+1).factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp (by omega : 2∣p+1)
    have no : ¬(2:ℕ)^2∣p+1 := by change ¬4∣p+1;omega
    have high : ¬2≤(p+1).factorization 2 := mt (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p) (k:=2)).mpr no
    omega
  let n := 2^k*d
  let c := (p+1).factorization 257
  have form : p+1=2*257^c := by simpa only [leaf,prod_empty,mul_one,val,pow_one,c] using G.shift_product p mem
  have base : (257:ZMod p)^n = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr src
  have sq : (257:ZMod p)^(2*n)=1 := by rw [Nat.mul_comm,pow_mul,base,neg_one_sq]
  have unit : (2:ZMod p)*(257:ZMod p)^c=1 := by
    have h := congrArg (fun t : ℕ=>(t:ZMod p)) form.symm
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add,Nat.cast_one,ZMod.natCast_self,zero_add] using h
  have two : (2:ZMod p)^(2*n)=1 := by
    have h := congrArg (fun x : ZMod p=>x^(2*n)) unit
    have cp : ((257:ZMod p)^c)^(2*n)=1 := by
      calc
        _ = ((257:ZMod p)^(2*n))^c := by rw [←pow_mul,←pow_mul,Nat.mul_comm c]
        _ = 1 := by rw [sq,one_pow]
    simpa only [mul_pow,cp,mul_one,one_pow] using h
  have result : (2:ℕ)^(2*n)≡1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ 1 _).mp (by simpa using two)
  exact result.symm.dvd'

theorem nonleaf {P : Finset ℕ} {B E F k d : ℕ} (G : Forest P B E) (hk : 1≤k)
    (hd : 0<d) (sf : Squarefree F) (included : F∣257^(2^k*d)+1) (members : ∀p∈F.primeFactors,p∈P)
    (large : 2^(2*(2^k*d))-1<F) :
    ∃p∈F.primeFactors,p∈P ∧ 2^(k+1)<p ∧ (children P p).Nonempty := by
  classical
  by_contra! none
  have all (p : ℕ) (hp : p∈F.primeFactors) : p∣2^(2*(2^k*d))-1 := by
    have mem := members p hp
    have pp := G.ordinary p mem
    have src := (Nat.dvd_of_mem_primeFactors hp).trans included
    have high := (root_size pp.1 pp.2.1 src).1
    exact leaf_div G hk mem (none p hp mem high) src
  have total := product_dvd (fun p hp=>(Nat.mem_primeFactors.mp hp).1) all
  rw [Nat.prod_primeFactors_of_squarefree sf] at total
  have nz : 0<2^(2*(2^k*d))-1 := by
    have ex : 2*(2^k*d)≠0 := by positivity
    have pos : 1<(2:ℕ)^(2*(2^k*d)) := Nat.one_lt_pow ex (by decide)
    omega
  exact large.not_ge (Nat.le_of_dvd nz total)

private theorem prime_power_large {k l h : ℕ} (lp : l.Prime) (large : 2<l) :
    2^(2*(2^k*l^(h+1)))-1<fibre (257^(2^k)) (l^(h+1)) := by
  let b := 2^k*l^h
  let Y := (257:ℕ)^b
  let F := fibre (257^(2^k)) (l^(h+1))
  have eq : F*(Y+1)=Y^l+1 := by
    have rad : radical (l^(h+1))=l := by simpa using radical_pow_of_prime lp.prime (n:=h+1) (Nat.succ_ne_zero h)
    have quot : l^(h+1)/l=l^h := by rw [pow_succ,Nat.mul_div_cancel _ lp.pos]
    have fresh : ¬l∣2 := fun dv=>(show l≠2 by omega) ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).mp dv)
    have raw := MixedCyclotomicEleven.expand_value lp fresh Y
    simp only [MixedCyclotomicEleven.two] at raw
    have Feq : F=MixedCyclotomicEleven.value (2*l) Y := by
      dsimp only [F,Y,b]
      rw [fibre_radical _ (pow_pos lp.pos _),rad,quot,←pow_mul]
      rfl
    rw [Feq]
    exact raw
  have bpos : 0<b := Nat.mul_pos (by positivity) (pow_pos lp.pos _)
  have ypos : 1<Y := Nat.one_lt_pow bpos.ne' (by decide)
  have mult : Y+1≤Y^2 := by nlinarith
  have lhs := Nat.mul_le_mul_left (Y^(l-2)) mult
  rw [←pow_add,show l-2+2=l by omega] at lhs
  have big : Y^(l-2)<F := by
    by_contra! bad
    have bad2 := Nat.mul_le_mul_right (Y+1) bad
    omega
  have shift : 2*(2^k*l^(h+1))=b*(2*l) := by dsimp [b];rw [pow_succ];ring
  have q : 2*l≤8*(l-2) := by omega
  have expo := Nat.mul_le_mul_left b q
  have powLe : 2^(2*(2^k*l^(h+1)))≤Y^(l-2) := by
    calc
      (2:ℕ)^(2*(2^k*l^(h+1)))≤2^(b*(8*(l-2))) := by rw [shift];exact Nat.pow_le_pow_right (by decide) expo
      _=256^(b*(l-2)) := by rw [show b*(8*(l-2))=8*(b*(l-2)) by ring,pow_mul];rfl
      _≤257^(b*(l-2)) := Nat.pow_le_pow_left (by decide) _
      _=Y^(l-2) := by rw [pow_mul]
  change 2^(2*(2^k*l^(h+1)))-1<F
  omega

theorem base_large (k : ℕ) : 2^(2*(2^k*1))-1<(257^(2^k)+1)/2 := by
  let h := 2^k
  have hp : 0<h := by positivity
  have two : 2≤(2:ℕ)^h := Nat.le_self_pow hp.ne' _
  have upper : 2*4^h ≤257^h := by
    calc
      2*4^h≤2^h*4^h := Nat.mul_le_mul_right _ two
      _=8^h := by rw [←mul_pow]; rfl
      _≤257^h := Nat.pow_le_pow_left (by decide) _
  change 2^(2*(h*1))-1<(257^h+1)/2
  rw [mul_one,pow_mul]
  change 4^h-1<(257^h+1)/2
  have positive : 0<(4:ℕ)^h := by positivity
  have lower : 4^h≤(257^h+1)/2 := (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr (by rw [Nat.mul_comm]; omega)
  exact lt_of_lt_of_le (Nat.sub_lt positive (by decide)) lower

#print axioms nonleaf
#print axioms prime_power_large
#print axioms base_large
end RepeatedNonleafRoots
