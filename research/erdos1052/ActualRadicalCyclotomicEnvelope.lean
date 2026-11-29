import BinaryFibreFactorization
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! This module integrates the checked squarefree Möbius envelope with radical
substitution. Its only local dependency is the original binary-fibre factorization. -/

namespace BinaryFibreFactorization
open Finset Polynomial UniqueFactorizationMonoid

/-- Substitution by `X^k` raises the index by `k` when `k` has no new prime factors. -/
theorem expand_cyclotomic_of_prime_support (R : Type*) [CommRing R] (n k : ℕ)
    (hk : 0<k) (support : ∀ p : ℕ, p.Prime → p∣k → p∣n) :
    expand R k (cyclotomic n R) = cyclotomic (n*k) R := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases one : k=1
    · simp [one]
    obtain ⟨p,hp,pk⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨v,hv⟩ := pk
    have vp : 0<v := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hv
      omega
    have small : v<k := by rw [hv]; simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt vp
    have vk : v∣k := by rw [hv]; exact dvd_mul_left v p
    have pn : p∣n := support p hp ⟨v,hv⟩
    calc
      expand R k (cyclotomic n R) = expand R p (expand R v (cyclotomic n R)) := by
        rw [hv,expand_mul]
      _ = expand R p (cyclotomic (n*v) R) := by
        rw [ih v small vp (fun q hq qv => support q hq (qv.trans vk))]
      _ = cyclotomic ((n*v)*p) R := cyclotomic_expand_eq_cyclotomic hp
        (dvd_mul_of_dvd_left pn v) R
      _ = cyclotomic (n*k) R := by rw [hv]; congr 1; ring

/-- The full polynomial substitution for the binary divisor fibre, over every commutative ring. -/
theorem cyclotomic_double_radical (R : Type*) [CommRing R] {d : ℕ} (hd : 0<d) :
    cyclotomic (2*d) R = expand R (d/radical d) (cyclotomic (2*radical d) R) := by
  let r := radical d
  let k := d/r
  have rd : r∣d := radical_dvd_self
  have factor : r*k=d := by change r*(d/r)=d; rw [Nat.mul_comm, Nat.div_mul_cancel rd]
  have kp : 0<k := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at factor
    omega
  have kd : k∣d := by rw [←factor]; exact dvd_mul_left k r
  have support (p : ℕ) (hp : p.Prime) (pk : p∣k) : p∣2*r := by
    have pr : p∣r := by
      change p ∣ radical d
      rw [Nat.radical_eq_prod_primeFactors]
      exact Finset.dvd_prod_of_mem (fun q : ℕ => q) (Nat.mem_primeFactors.mpr ⟨hp,pk.trans kd,hd.ne'⟩)
    exact pr.trans (dvd_mul_left r 2)
  change cyclotomic (2*d) R = expand R k (cyclotomic (2*r) R)
  rw [expand_cyclotomic_of_prime_support R (2*r) k kp support, Nat.mul_assoc, factor]

/-- At every natural base, evaluation at label `d` equals the radical label evaluated
at the powered base. In particular this applies to all odd nonsquarefree labels. -/
theorem fibre_radical (b : ℕ) {d : ℕ} (hd : 0<d) :
    fibre b d = fibre (b^(d/radical d)) (radical d) := by
  unfold fibre
  rw [cyclotomic_double_radical ℤ hd, expand_eval, Nat.cast_pow]

/-- Normalization by the leading power commutes with radical substitution at odd labels. -/
theorem normalized_fibre_radical (b : ℕ) {d : ℕ} (odd : Odd d) :
    (fibre b d : ℚ) / (b:ℚ)^d.totient =
      (fibre (b^(d/radical d)) (radical d) : ℚ) /
        ((b^(d/radical d):ℕ):ℚ)^(radical d).totient := by
  have hd : 0<d := by obtain ⟨k,hk⟩ := odd; omega
  have oddRad : Odd (radical d) := Odd.of_dvd_nat odd radical_dvd_self
  have degree := congrArg Polynomial.natDegree (cyclotomic_double_radical ℤ hd)
  simp only [natDegree_expand,natDegree_cyclotomic,Nat.totient_two_mul_of_odd odd,
    Nat.totient_two_mul_of_odd oddRad] at degree
  have deg : d.totient = d/radical d * (radical d).totient := degree.trans (Nat.mul_comm ..)
  rw [fibre_radical b hd, deg, Nat.cast_pow, pow_mul]

/-- The same evaluation formula using just the finite product of distinct primes. -/
theorem fibre_primeFactors_prod (b : ℕ) {d : ℕ} (hd : 0<d) :
    fibre b d = fibre (b^(d/(∏ p ∈ d.primeFactors, p))) (∏ p ∈ d.primeFactors, p) := by
  simpa only [Nat.radical_eq_prod_primeFactors] using fibre_radical b hd

/-- When `d` is nonsquarefree, its radical quotient is at least the stated lower
bound on prime divisors of `d`. The assignment's threshold is `L = 5`. -/
theorem le_radical_quotient {d L : ℕ} (hd : 0<d) (hs : ¬Squarefree d)
    (low : ∀ p : ℕ, p.Prime → p∣d → L≤p) : L≤d/radical d := by
  let k := d/radical d
  have factor : k*radical d=d := Nat.div_mul_cancel radical_dvd_self
  have kp : 0<k := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at factor
    omega
  have ne : k≠1 := by
    intro one
    rw [one,one_mul] at factor
    exact hs (factor ▸ squarefree_radical)
  obtain ⟨p,hp,pk⟩ := Nat.exists_prime_and_dvd ne
  have kd : k∣d := by rw [←factor]; exact dvd_mul_right k (radical d)
  exact (low p hp (pk.trans kd)).trans (Nat.le_of_dvd kp pk)

#print axioms normalized_fibre_radical
#print axioms fibre_primeFactors_prod
#print axioms le_radical_quotient
#print axioms expand_cyclotomic_of_prime_support
#print axioms cyclotomic_double_radical
#print axioms fibre_radical
end BinaryFibreFactorization


namespace FibreEnvelope
open Finset ArithmeticFunction

/-- Normalize the factorization of every divisor layer of X^m+1 and invert
on divisors. The result is directly in the small parameter 1/X. -/
theorem normalized_fibre {X : ℚ} (positive : 0<X) {m : ℕ} (hm : 0<m)
    (F : ℕ → ℚ) (nz : ∀d,0<d → F d≠0)
    (layers : ∀d,0<d → d∣m → (∏t∈d.divisors,F t)=X^d+1) :
    F m/X^m.totient =
      ∏t∈m.divisors,(1+(1/X)^t)^ArithmeticFunction.moebius (m/t) := by
  let norm (t : ℕ) := F t/X^t.totient
  let mass (t : ℕ) := 1+(1/X)^t
  let S : Set ℕ := {d | d∣m}
  have down (a b : ℕ) (div : a∣b) (inS : b∈S) : a∈S := div.trans inS
  have good (d : ℕ) (hd : 0<d) (inS : d∈S) :
      (∏t∈d.divisors,norm t)=mass d := by
    dsimp only [norm,mass]
    rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,Nat.sum_totient,layers d hd inS]
    rw [div_pow,one_pow]
    field_simp [positive.ne']
  have fnz (t : ℕ) (ht : 0<t) : norm t≠0 := div_ne_zero (nz t ht) (pow_ne_zero _ positive.ne')
  have mnz (t : ℕ) (_ : 0<t) : mass t≠0 := by dsimp [mass]; positivity
  have eq := (prod_eq_iff_prod_pow_moebius_eq_on_of_nonzero S down fnz mnz).mp good m hm (dvd_refl m)
  rw [Nat.prod_divisorsAntidiagonal' (fun i j => mass j ^ ArithmeticFunction.moebius i)] at eq
  exact eq.symm

#print axioms normalized_fibre
end FibreEnvelope

namespace FibreEnvelope
open BinaryFibreFactorization
/-- The normalized actual cyclotomic value at any odd index is a signed
product of factors with reciprocal powers of the integer base. -/
theorem normalized_cyclotomic {b m : ℕ} (hb : 1 < b) (hm : Odd m) :
    (fibre b m : ℚ)/(b:ℚ)^m.totient =
      ∏ t ∈ m.divisors, (1+(1/(b:ℚ))^t)^ArithmeticFunction.moebius (m/t) := by
  have pos : 0 < m := by obtain ⟨k,h⟩ := hm; omega
  apply normalized_fibre (by exact_mod_cast (show 0 < b by omega)) pos
      (fun d => (fibre b d : ℚ))
  · intro d hd
    exact_mod_cast (show fibre b d ≠ 0 from (by have := one_lt_fibre hb hd; omega))
  · intro d hd div
    exact_mod_cast (product_fibres hb (Odd.of_dvd_nat hm div)).symm

#print axioms normalized_cyclotomic
end FibreEnvelope

namespace FibreEnvelope
open Finset

/-- A product of factors 1+t and their reciprocals lies between 1-s and
1/(1-s), where s is the sum of the nonnegative perturbations. -/
theorem signed_product {ι : Type*} (S : Finset ι) (t f : ι → ℚ)
    (nonneg : ∀i∈S,0≤t i)
    (forms : ∀i∈S,f i=1+t i ∨ f i=(1+t i)⁻¹)
    (small : (∑i∈S,t i)<1) :
    1-(∑i∈S,t i) ≤ ∏i∈S,f i ∧ (∏i∈S,f i)≤1/(1-∑i∈S,t i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [sum_insert hi] at small ⊢
    rw [prod_insert hi]
    have x := nonneg i (mem_insert_self ..)
    have z := sum_nonneg (s:=S) (f:=t) (fun j hj => nonneg j (mem_insert_of_mem hj))
    have h := ih (fun j hj => nonneg j (mem_insert_of_mem hj))
      (fun j hj => forms j (mem_insert_of_mem hj)) (by linarith)
    have unit : 0<1+t i := by linarith
    have lo : 1-t i ≤ f i := by
      rcases forms i (mem_insert_self ..) with eq|eq
      · rw [eq]; linarith
      · rw [eq,←one_div,le_div_iff₀ unit]; nlinarith [sq_nonneg (t i)]
    have upper : f i ≤ 1+t i := by
      rcases forms i (mem_insert_self ..) with eq|eq
      · exact eq.le
      · rw [eq,←one_div,div_le_iff₀ unit]; nlinarith [sq_nonneg (t i)]
    have posprod : 0≤∏j∈S,f j := by linarith [h.1]
    constructor
    · have cmp := mul_le_mul lo h.1 (by linarith) (by linarith : 0≤f i)
      nlinarith [mul_nonneg x z]
    · apply (le_div_iff₀ (by linarith)).mpr
      have cmp := mul_le_mul_of_nonneg_right upper posprod
      have top := (le_div_iff₀ (by linarith)).mp h.2
      calc (f i*(∏j∈S,f j))*(1-(t i+∑j∈S,t j)) ≤
              ((1+t i)*(∏j∈S,f j))*(1-(t i+∑j∈S,t j)) :=
                mul_le_mul_of_nonneg_right cmp (by linarith)
           _ ≤ (∏j∈S,f j)*(1-∑j∈S,t j) := by
              have loss : (1+t i)*(1-(t i+∑j∈S,t j))≤1-∑j∈S,t j := by
                nlinarith [sq_nonneg (t i),mul_nonneg x z]
              nlinarith [mul_le_mul_of_nonneg_left loss posprod]
           _ ≤ 1 := top

#print axioms signed_product

/-- A finite selection of powers from y^b onward obeys the full geometric tail bound. -/
theorem sparse_tail (T : Finset ℕ) (b : ℕ) (above : ∀t∈T,b≤t)
    {y : ℚ} (pos : 0≤y) (small : y<1) :
    (∑t∈T,y^t)≤y^b/(1-y) := by
  let stop := b+T.sup id+1
  have sub : T⊆Ico b stop := by
    intro t ht
    have high : t≤T.sup id := Finset.le_sup (f:=id) ht
    exact mem_Ico.mpr ⟨above t ht,by dsimp [stop]; omega⟩
  have cmp := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun t : ℕ => y^t) sub
    (fun t _ _ => pow_nonneg pos t)
  have geom := geom_sum_Ico_mul_neg y (m:=b) (n:=stop) (by dsimp [stop]; omega)
  apply cmp.trans
  apply (le_div_iff₀ (by linarith)).mpr
  rw [geom]
  linarith [pow_nonneg pos stop]

/-- Bracket any signed cyclotomic tail starting at exponent b. -/
theorem sparse_signed_product (T : Finset ℕ) (b : ℕ) (above : ∀t∈T,b≤t)
    {y : ℚ} (pos : 0≤y) (small : y<1) (budget : y^b/(1-y)<1)
    (f : ℕ → ℚ) (signs : ∀t∈T, f t=1+y^t ∨ f t=(1+y^t)⁻¹) :
    1-y^b/(1-y) ≤ ∏t∈T,f t ∧ (∏t∈T,f t)≤1/(1-y^b/(1-y)) := by
  have mass := sparse_tail T b above pos small
  have bracket := signed_product T (fun t => y^t) f (fun t _ => pow_nonneg pos t) signs (mass.trans_lt budget)
  exact ⟨(by linarith : 1-y^b/(1-y)≤1-∑t∈T,y^t).trans bracket.1,
    bracket.2.trans (one_div_le_one_div_of_le (by linarith) (by linarith))⟩

#print axioms sparse_signed_product


/-- In an odd-support cyclotomic factor the first postconstant divisor has
positive Möbius sign. It dominates every subsequent signed factor. -/
theorem odd_mobius_mass (T : Finset ℕ) (l : ℕ) (hl : l∈T) (five : 5≤l)
    (least : ∀t∈T,l≤t) (f : ℕ → ℚ) {y : ℚ} (pos : 0<y) (small : y≤1/256)
    (forms : ∀t∈T,f t=1+y^t ∨ f t=(1+y^t)⁻¹) (lead : f l=1+y^l) :
    1+y-3*y^5 ≤ (1+y)/(∏t∈T,f t) ∧ (1+y)/(∏t∈T,f t)<1+y := by
  have y1 : y<1 := by linarith
  have yd : 0<1-y := by linarith
  have z0 : 0<y^l := pow_pos pos _
  have z1 : y^l≤1 := pow_le_one₀ pos.le y1.le
  have half : y^(l+1)/(1-y)<1 := by
    rw [div_lt_iff₀ yd,pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right z1 pos.le]
  have high (t : ℕ) (ht : t∈T.erase l) : l+1≤t := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ht
    have := least t mem
    omega
  have tail := sparse_signed_product (T.erase l) (l+1) high pos.le y1 half f
    (fun t ht => forms t (Finset.mem_of_mem_erase ht))
  have big : 1<∏t∈T,f t := by
    rw [← Finset.mul_prod_erase T f hl,lead]
    have coeff : 1 < (1+y^l)*(1-y^(l+1)/(1-y)) := by
      rw [pow_succ]
      field_simp [yd.ne']
      have yz : y^l*y≤y := by simpa using mul_le_mul_of_nonneg_right z1 pos.le
      nlinarith [mul_pos z0 (show 0<1-2*y-y^l*y by linarith)]
    exact coeff.trans_le (mul_le_mul_of_nonneg_left tail.1 (by linarith))
  have yfive : y^5≤y := by
    calc y^5 = y^4*y := by ring
         _ ≤ 1*y := mul_le_mul_of_nonneg_right (pow_le_one₀ pos.le y1.le) pos.le
         _ = y := one_mul _
  have b5 : y^5/(1-y)<1 := (div_lt_iff₀ yd).mpr (by linarith)
  have all := sparse_signed_product T 5 (fun t ht => five.trans (least t ht)) pos.le y1 b5 f forms
  have recBound : (1-y^5/(1-y))≤1/(∏t∈T,f t) := by
    apply (le_div_iff₀ (by linarith)).mpr
    have le := (le_div_iff₀ (show 0<1-y^5/(1-y) by linarith)).mp all.2
    linarith only [le, mul_comm (∏t∈T,f t) (1-y^5/(1-y))]
  constructor
  · have lower : 1+y-3*y^5 ≤ (1+y)*(1-y^5/(1-y)) := by
      field_simp [yd.ne']
      nlinarith [mul_nonneg (pow_nonneg pos.le 5) (show 0≤2-4*y by linarith)]
    have b := mul_le_mul_of_nonneg_left recBound (show 0≤1+y by linarith)
    simpa [div_eq_mul_inv] using lower.trans b
  · apply (div_lt_iff₀ (by linarith)).mpr
    nlinarith [mul_pos (show 0<1+y by linarith) (sub_pos.mpr big)]

#print axioms odd_mobius_mass

/-- Inverting all signs converts the even-support normalized factor to the
odd-sign estimate, and also gives a strict lower bound of one. -/
theorem even_mobius_mass (T : Finset ℕ) (l : ℕ) (hl : l ∈ T) (five : 5 ≤ l)
    (least : ∀ t ∈ T, l ≤ t) (f : ℕ → ℚ) {y : ℚ} (pos : 0 < y) (small : y ≤ 1/256)
    (forms : ∀ t ∈ T, f t = 1+y^t ∨ f t = (1+y^t)⁻¹) (lead : f l = (1+y^l)⁻¹) :
    1 < (1+y)*(∏ t ∈ T, f t) ∧ (1+y)*(∏ t ∈ T, f t) < 1+y := by
  have invForms (t : ℕ) (ht : t ∈ T) :
      (f t)⁻¹ = 1+y^t ∨ (f t)⁻¹ = (1+y^t)⁻¹ := by
    rcases forms t ht with h | h
    · exact Or.inr (congrArg Inv.inv h)
    · exact Or.inl (by simp [h])
  have bounds := odd_mobius_mass T l hl five least (fun t => (f t)⁻¹) pos small
    invForms (by simp [lead])
  simp only [Finset.prod_inv_distrib, div_eq_mul_inv, inv_inv] at bounds
  have power : y^4 ≤ (1/256 : ℚ)^4 := pow_le_pow_left₀ pos.le small 4
  have gap : 0 < y*(1-3*y^4) := mul_pos pos (by norm_num at power; linarith)
  exact ⟨lt_of_lt_of_le (by nlinarith only [gap]) bounds.1, bounds.2⟩

#print axioms even_mobius_mass

open ArithmeticFunction Finset
/-- Möbius inversion at a squarefree index flips the sign at its least
prime. Every other nonconstant factor meets the signed-tail hypotheses. -/
theorem squarefree_mass_cases {k : ℕ} (hk : 1 < k) (hs : Squarefree k)
    (five : 5 ≤ k.minFac) {y : ℚ} (pos : 0 < y) (small : y ≤ 1/256) :
    let γ := ∏ t ∈ k.divisors, (1+y^t)^moebius (k/t)
    (moebius k = -1 → 1+y-3*y^5 ≤ γ⁻¹ ∧ γ⁻¹ < 1+y) ∧
    (moebius k = 1 → 1 < γ ∧ γ < 1+y) := by
  let T := k.divisors.erase 1
  let f := fun t : ℕ => (1+y^t)^moebius (k/t)
  have one : 1 ∈ k.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
  have lp := Nat.minFac_prime (show k ≠ 1 by omega)
  have ld := Nat.minFac_dvd k
  have lm : k.minFac ∈ T := mem_erase.mpr ⟨lp.ne_one,Nat.mem_divisors.mpr ⟨ld,by omega⟩⟩
  have least (t : ℕ) (ht : t ∈ T) : k.minFac ≤ t := by
    obtain ⟨ne,hd⟩ := mem_erase.mp ht
    have := Nat.pos_of_mem_divisors hd
    exact Nat.minFac_le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
  have forms (t : ℕ) (ht : t ∈ T) : f t = 1+y^t ∨ f t = (1+y^t)⁻¹ := by
    have div := Nat.dvd_of_mem_divisors (mem_of_mem_erase ht)
    have sq := hs.squarefree_of_dvd (Nat.div_dvd_of_dvd div)
    rcases moebius_ne_zero_iff_eq_or.mp (moebius_ne_zero_iff_squarefree.mpr sq) with h | h
    · exact Or.inl (by simp [f,h])
    · exact Or.inr (by simp [f,h])
  have eq := Nat.div_mul_cancel ld
  have cp := Nat.coprime_of_squarefree_mul (eq.symm ▸ hs)
  have mult := isMultiplicative_moebius.map_mul_of_coprime cp
  rw [eq,moebius_apply_prime lp] at mult
  change (moebius k = -1 → _ ≤ (∏ t ∈ k.divisors, f t)⁻¹ ∧ _ ) ∧ _
  rw [← Finset.mul_prod_erase k.divisors f one]
  constructor
  · intro sign
    have lead : moebius (k/k.minFac) = 1 := by omega
    have bounds := odd_mobius_mass T k.minFac lm five least f pos small forms (by simp [f,lead])
    have unit : f 1 = (1+y)⁻¹ := by simp [f,sign]
    rw [unit]
    simpa [div_eq_mul_inv,T,mul_comm] using bounds
  · intro sign
    have lead : moebius (k/k.minFac) = -1 := by omega
    have bounds := even_mobius_mass T k.minFac lm five least f pos small forms (by simp [f,lead])
    have unit : f 1 = 1+y := by simp [f,sign]
    rw [unit]
    exact bounds

#print axioms squarefree_mass_cases
end FibreEnvelope
namespace FibreEnvelope
open BinaryFibreFactorization ArithmeticFunction
/-- Actual positive cyclotomic fibres at large base separate on opposite
sides of 1 according to the Möbius sign of their squarefree index. -/
theorem actual_squarefree_envelope {b k : ℕ} (base : 256 ≤ b) (odd : Odd k)
    (hk : 1 < k) (hs : Squarefree k) (five : 5 ≤ k.minFac) :
    let y : ℚ := 1/(b:ℚ)
    let γ : ℚ := (fibre b k : ℚ)/(b:ℚ)^k.totient
    (moebius k = -1 → 1+y-3*y^5 ≤ γ⁻¹ ∧ γ⁻¹ < 1+y) ∧
    (moebius k = 1 → 1 < γ ∧ γ < 1+y) := by
  dsimp only
  rw [normalized_cyclotomic (by omega) odd]
  apply squarefree_mass_cases hk hs five
  · exact one_div_pos.mpr (by exact_mod_cast (show 0 < b by omega))
  · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast base)
#print axioms actual_squarefree_envelope
end FibreEnvelope

namespace FibreEnvelope
open BinaryFibreFactorization ArithmeticFunction UniqueFactorizationMonoid

private theorem powered_base_lower {b d : ℕ} (base : 256≤b) (hd : 0<d) :
    256 ≤ b^(d/radical d) := by
  have positive : 0<d/radical d := by
    have factor : d/radical d * radical d=d := Nat.div_mul_cancel radical_dvd_self
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at factor
    omega
  exact base.trans (Nat.le_self_pow positive.ne' b)

/-- The Möbius envelopes for the actual fibre at any nontrivial odd label,
including nonsquarefree labels, with the leading power normalized away. -/
theorem actual_radical_envelope {b d : ℕ} (base : 256≤b) (odd : Odd d)
    (hd : 1<d) (five : 5≤d.minFac) :
    let k := radical d
    let X := b^(d/k)
    let y : ℚ := 1/(X:ℚ)
    let γ : ℚ := (fibre b d : ℚ)/(b:ℚ)^d.totient
    (moebius k = -1 → 1+y-3*y^5 ≤ γ⁻¹ ∧ γ⁻¹ < 1+y) ∧
    (moebius k = 1 → 1 < γ ∧ γ < 1+y) := by
  have hk : 1 < radical d := Nat.one_lt_radical_iff.mpr hd
  have prime := Nat.minFac_prime hk.ne'
  have minFive : 5 ≤ (radical d).minFac := five.trans
    (Nat.minFac_le_of_dvd prime.two_le ((Nat.minFac_dvd _).trans radical_dvd_self))
  dsimp only
  rw [normalized_fibre_radical b odd]
  exact actual_squarefree_envelope (powered_base_lower base (by omega))
    (Odd.of_dvd_nat odd radical_dvd_self) hk squarefree_radical minFive

/-- The sign of the deviation from one and the uniform strict upper envelope. -/
theorem actual_radical_sign {b d : ℕ} (base : 256≤b) (odd : Odd d)
    (hd : 1<d) (five : 5≤d.minFac) :
    let γ : ℚ := (fibre b d : ℚ)/(b:ℚ)^d.totient
    (moebius (radical d) = -1 → γ < 1) ∧
    (moebius (radical d) = 1 → 1 < γ) ∧ γ < 257/256 := by
  let X := b^(d/radical d)
  let y : ℚ := 1/(X:ℚ)
  let γ : ℚ := (fibre b d : ℚ)/(b:ℚ)^d.totient
  have Xge : 256≤X := powered_base_lower base (by omega)
  have yp : 0<y := one_div_pos.mpr (by exact_mod_cast (show 0<X by omega))
  have small : y ≤ (1/256:ℚ) := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast Xge)
  have pow4 := pow_le_pow_left₀ yp.le small 4
  have coefficient : 3*y^4<1 := by norm_num at pow4; linarith
  have tiny : 3*y^5<y := by
    calc 3*y^5 = 3*y^4*y := by ring
         _ < 1*y := mul_lt_mul_of_pos_right coefficient yp
         _ = y := one_mul y
  obtain ⟨minus,plus⟩ := actual_radical_envelope base odd hd five
  have below (sign : moebius (radical d) = -1) : γ<1 := by
    have lower : 1+y-3*y^5 ≤ γ⁻¹ := (minus sign).1
    have invBig : 1 < γ⁻¹ := by linarith
    exact (one_lt_inv₀ (inv_pos.mp (lt_trans zero_lt_one invBig))).mp invBig
  have upperPlus (sign : moebius (radical d) = 1) : γ < 257/256 := by
    have upper : γ < 1+y := (plus sign).2
    linarith
  refine ⟨below,fun sign => (plus sign).1,?_⟩
  rcases moebius_ne_zero_iff_eq_or.mp (moebius_ne_zero_iff_squarefree.mpr
    (squarefree_radical : Squarefree (radical d))) with sign | sign
  · exact upperPlus sign
  · exact (below sign).trans (by norm_num)

theorem gamma_lt_257_div_256 {b d : ℕ} (base : 256≤b) (odd : Odd d)
    (hd : 1<d) (five : 5≤d.minFac) :
    (fibre b d : ℚ)/(b:ℚ)^d.totient < 257/256 :=
  (actual_radical_sign base odd hd five).2.2

#print axioms actual_radical_envelope
#print axioms actual_radical_sign
#print axioms gamma_lt_257_div_256
end FibreEnvelope
