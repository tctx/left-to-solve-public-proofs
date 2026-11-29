import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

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

end FibreEnvelope
