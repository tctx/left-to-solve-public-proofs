import Mathlib.Tactic.FieldSimp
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

private theorem euler_linear {ι : Type*} (P : Finset ι) (r : ι → ℚ)
    (pos : ∀ q ∈ P, 0 ≤ r q) : 1+(∑ q ∈ P, r q) ≤ ∏ q ∈ P, (1+r q) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert q P h ih =>
    rw [sum_insert h,prod_insert h]
    have r0 := pos q (mem_insert_self ..)
    have old := fun t ht => pos t (mem_insert_of_mem ht)
    have lin := ih old
    have s0 := sum_nonneg old
    nlinarith [mul_nonneg r0 s0, mul_le_mul_of_nonneg_left lin (show 0 ≤ 1+r q by linarith)]

/-- The two geometric path estimates suffice to put the dyadic weight
within 4/X of one, uniformly in the number of branches. -/
theorem path_weight_window {ι : Type*} (P : Finset ι) (r : ι → ℚ)
    (pos : ∀ q ∈ P, 0 ≤ r q) {u W : ℚ} (up : 0 < u) (small : u ≤ 1/256)
    (lo : 1+u-3*u^5 ≤ ∏ q ∈ P,(1+r q)) (hi : (∏ q ∈ P,(1+r q)) < 1+u)
    (pre : W*u ≤ ∑ q ∈ P, r q)
    (cover : (∑ q ∈ P,r q)*(1-u) ≤ W*u+u^2) :
    1-4*u ≤ W ∧ W < 1 := by
  let A := ∑ q ∈ P, r q
  let M := ∏ q ∈ P,(1+r q)
  have linear : 1+A ≤ M := euler_linear P r pos
  have au : A < u := by linarith
  have a0 : 0 ≤ A := sum_nonneg pos
  have product := (signed_product P r (fun q => 1+r q) pos (fun _ _ => Or.inl rfl)
    (show A < 1 by linarith)).2
  have mulBound : M*(1-A) ≤ 1 := (le_div_iff₀ (show 0 < 1-A by linarith)).mp product
  have ma : M*A ≤ (1+u)*A := mul_le_mul_of_nonneg_right hi.le a0
  have ua : u*A ≤ u*u := mul_le_mul_of_nonneg_left au.le up.le
  have p3 : u^3 ≤ (1/256:ℚ)^3 := pow_le_pow_left₀ up.le small 3
  have err : 3*u^5 ≤ u^2 := by
    nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1-3*u^3 by norm_num at p3; linarith)]
  change 1+u-3*u^5 ≤ M at lo
  change A*(1-u) ≤ W*u+u^2 at cover
  change W*u ≤ A at pre
  constructor
  · apply (mul_le_mul_iff_left₀ up).mp
    nlinarith [mulBound,ma,ua]
  · apply (mul_lt_mul_iff_left₀ up).mp
    nlinarith

#print axioms path_weight_window

/-- A pre-merge prefix estimate and a first-merge cover rule out a
nonsquarefree uncharged odd-support fibre once the finite table is supplied. -/
theorem forest_window_contradiction {ι : Type*} (P : Finset ι) (r : ι → ℚ)
    (pos : ∀ q ∈ P, 0 ≤ r q) {X W L H : ℚ} (large : 1536 < X)
    (massLo : 1+1/X-3*(1/X)^5 ≤ ∏q∈P,(1+r q))
    (massHi : (∏q∈P,(1+r q)) < 1+1/X)
    (partition : (∑q∈P,r q)=L+H) (mergedNonneg : 0 ≤ H)
    (preLo : W/X ≤ L) (preHi : L*(X-1) ≤ W)
    (merged : H ≤ 1/(X*(X-1))) (table : W<1 → W≤383/384) : False := by
  have xp : 0<X := by linarith
  have xm : 0<X-1 := by linarith
  have small : 1/X ≤ 1/256 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have low : W*(1/X) ≤ ∑q∈P,r q := by rw [partition]; simpa [div_eq_mul_inv] using (by linarith : W/X ≤ L+H)
  have high : (∑q∈P,r q)*(1-1/X) ≤ W*(1/X)+(1/X)^2 := by
    have budget := (le_div_iff₀ (mul_pos xp xm)).mp merged
    rw [partition]
    field_simp [xp.ne']
    nlinarith [mul_le_mul_of_nonneg_right preHi xp.le]
  obtain ⟨l,h⟩ := path_weight_window P r pos (one_div_pos.mpr xp) small massLo massHi low high
  have t := table h
  have eps : 4*(1/X) < 1/384 := by
    field_simp [xp.ne']
    linarith
  linarith
#print axioms forest_window_contradiction
end FibreEnvelope
