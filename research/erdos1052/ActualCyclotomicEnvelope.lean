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


/-!
The divisor-indexed fibres are the absolute cyclotomic values used in
`MixedCyclotomicFibers.lean`. Evaluation and cancellation follow its
`cyclotomic_half_dvd` argument, applied here to the complete product.
-/
namespace BinaryFibreFactorization
open Finset Polynomial

noncomputable def fibre (b d : ℕ) : ℕ := ((cyclotomic (2*d) ℤ).eval (b : ℤ)).natAbs

private theorem natAbs_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [prod_insert ha, Int.natAbs_mul, ih]

/-- For odd `m`, the divisors introduced by doubling `m` are `2*d` with `d ∣ m`. -/
theorem new_divisors {m : ℕ} (hm : Odd m) :
    (2*m).divisors \ m.divisors = m.divisors.image (2*·) := by
  have hm0 : m ≠ 0 := by obtain ⟨k,hk⟩ := hm; omega
  have h2m : 2*m ≠ 0 := by omega
  ext x
  simp only [mem_sdiff, mem_image]
  constructor
  · rintro ⟨hxm,hn⟩
    have hx : 2 ∣ x := by
      by_contra h
      have odd : Odd x := Nat.not_even_iff_odd.mp (by simpa only [even_iff_two_dvd] using h)
      exact hn (Nat.mem_divisors.mpr ⟨(Nat.coprime_two_right.mpr odd).dvd_of_dvd_mul_left
        (Nat.dvd_of_mem_divisors hxm),hm0⟩)
    obtain ⟨d,rfl⟩ := hx
    exact ⟨d,Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
      (Nat.dvd_of_mem_divisors hxm),hm0⟩,rfl⟩
  · rintro ⟨d,hd,rfl⟩
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors hd),h2m⟩,?_⟩
    intro h
    have two : 2 ∣ m := (dvd_mul_right 2 d).trans (Nat.dvd_of_mem_divisors h)
    obtain ⟨t,ht⟩ := hm
    omega

/-- Exact factorization of the odd-exponent shifted power. -/
theorem product_fibres {b m : ℕ} (hb : 1<b) (hm : Odd m) :
    b^m+1 = ∏ d ∈ m.divisors, fibre b d := by
  have hm0 : m ≠ 0 := by obtain ⟨k,hk⟩ := hm; omega
  have h := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
    (dvd_mul_left m 2) (by omega : 2*m ≠ 0)
  rw [new_divisors hm, Finset.prod_image (by intro x _ y _ h; dsimp at h; omega)] at h
  have value := congrArg (Polynomial.eval (b:ℤ)) h
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one,eval_prod] at value
  have nz : (b:ℤ)^m-1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (Nat.one_lt_pow hm0 hb).ne'
  have cancel : (b:ℤ)^m+1 = ∏ d ∈ m.divisors, (cyclotomic (2*d) ℤ).eval (b:ℤ) := by
    apply mul_left_cancel₀ nz
    rw [value,two_mul,pow_add]
    ring
  have valueAbs := congrArg Int.natAbs cancel
  calc
    b^m+1 = ((b^m+1 : ℕ) : ℤ).natAbs := (Int.natAbs_natCast _).symm
    _ = ((b:ℤ)^m+1).natAbs := by simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    _ = _ := valueAbs.trans (natAbs_prod _ _)

/-- The binary seed in the 257 branch. -/
theorem binary_seed {m : ℕ} (hm : Odd m) :
    256^m+1 = ∏ d ∈ m.divisors, fibre 256 d := product_fibres (by decide) hm

/-- The distinguished label supplies exactly the seed prime at base 256. -/
theorem fibre_one {b : ℕ} (hb : 1<b) : fibre b 1 = b+1 := by
  simpa using (product_fibres hb (show Odd 1 by decide)).symm

/-- Each positive label has a nontrivial fibre. -/
theorem one_lt_fibre {b d : ℕ} (hb : 1<b) (hd : 0<d) : 1 < fibre b d := by
  have bound := sub_one_pow_totient_lt_natAbs_cyclotomic_eval
    (show 1<2*d by omega) (show b≠1 by omega)
  have nonzero : 0 < (b-1)^(2*d).totient := pow_pos (by omega) _
  exact (show 1 ≤ (b-1)^(2*d).totient by omega).trans_lt bound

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
