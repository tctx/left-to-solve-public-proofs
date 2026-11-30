import KnownParentCut
import JointListArithmetic

/-! A root-count terminal certificate for a state of the finite ordinary-prime search. -/
namespace JointListKernel
open Finset JointClosedCut
open private JointListArithmetic.pair_spec from JointListArithmetic

def availableRoot (K : List ℕ) (q : ℕ) : Bool := K.all fun p => decide (¬q ∣ p+1)

def rootLowHit (I : Input) (h : ℕ) (K : List ℕ) (U : List Label) : Bool :=
  let Q := U.map Label.value
  let pair := productPair Q
  let c := (Q.filter (availableRoot K)).length
  decide (pair.1*(I.cutoff+1)^c*I.capN*windowscale ≤ h*pair.2*(I.cutoff-1)^c*I.capD)

private theorem list_euler_bound (Q : List ℕ) :
    (∏q ∈ Q.toFinset, mass q) ≤ (Q.map mass).prod := by
  induction Q with
  | nil => simp
  | cons v Q ih =>
    simp only [List.toFinset_cons,List.map_cons,List.prod_cons]
    have pos : 0 ≤ (Q.map mass).prod := List.prod_nonneg (by
      intro x hx
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
      unfold mass
      positivity)
    by_cases h : v ∈ Q.toFinset
    · rw [Finset.insert_eq_of_mem h]
      exact ih.trans (le_mul_of_one_le_left pos (le_add_of_nonneg_right (by positivity)))
    · rw [Finset.prod_insert h]
      exact mul_le_mul_of_nonneg_left ih (by unfold mass; positivity)

private theorem rootCount_bound (Q K : List ℕ) :
    (Q.toFinset.filter (fun p => ∀q∈K.toFinset,¬p∣q+1)).card ≤ (Q.filter (availableRoot K)).length := by
  have same : Q.toFinset.filter (fun p => ∀q∈K.toFinset,¬p∣q+1) = (Q.filter (availableRoot K)).toFinset := by
    ext p
    simp [availableRoot]
  rw [same]
  exact List.toFinset_card_le _

theorem rootLowHit_false {I : Input} {h a e : ℕ} {P F : Finset ℕ}
    (ht : 2 ≤ I.cutoff) (den : 0 < I.capD)
    (smooth : ∀{L : Finset ℕ}, (∀x∈L,I.cutoff < x) →
      (∀x∈L,∃ k j : ℕ,1≤k ∧ x+1=2^k*257^j) → (∏x∈L,B x) ≤ (I.capN:ℚ)/I.capD)
    (pr : ∀p∈P,p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (sub : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1→q∈F)
    (K : List ℕ) (U : List Label) (must : ∀p∈K,p∈F.filter (·≤I.cutoff))
    (may : ∀p∈F.filter (·≤I.cutoff), ∃l∈U,l.value=p)
    (near : (h:ℚ)/windowscale < ∏p∈F,mass p) : rootLowHit I h K U=false := by
  classical
  let Q := U.map Label.value
  let c := (Q.filter (availableRoot K)).length
  have core : K.toFinset ⊆ F.filter (·≤I.cutoff) := fun p hp=>must p (List.mem_toFinset.mp hp)
  have pool : F.filter (·≤I.cutoff) ⊆ Q.toFinset := by
    intro p hp
    obtain ⟨l,hl,eq⟩ := may p hp
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,hl,eq⟩)
  have upper := known_parent_cut ht smooth pr bal sub closed core pool
  have unit : 1 ≤ B I.cutoff := by
    have pos : (0:ℚ)<(I.cutoff:ℚ)-1 := by apply sub_pos.mpr; exact_mod_cast (show 1<I.cutoff by omega)
    apply (le_div_iff₀ pos).mpr
    linarith
  rcases eq : productPair Q with ⟨n,d⟩
  have pair := JointListArithmetic.pair_spec Q
  rw [eq] at pair
  dsimp only at pair
  have d0 : (0:ℚ)<d := by exact_mod_cast pair.1
  have dv : (Q.map mass).prod=(n:ℚ)/d := (eq_div_iff d0.ne').mpr pair.2.symm
  have u : (h:ℚ)/windowscale < ((n:ℚ)/d)*(B I.cutoff)^c*((I.capN:ℚ)/I.capD) := by
    apply (near.trans_le upper).trans_le
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul ((list_euler_bound Q).trans dv.le)
      (pow_le_pow_right₀ unit (rootCount_bound Q K)) (pow_nonneg (zero_le_one.trans unit) _) (by positivity)
  have ws : (0:ℚ)<windowscale := by norm_num [windowscale]
  have rt : (0:ℚ)<(I.cutoff:ℚ)-1 := by apply sub_pos.mpr; exact_mod_cast (show 1<I.cutoff by omega)
  have rt' : (0:ℚ)<((I.cutoff-1:ℕ):ℚ) := by exact_mod_cast (show 0<I.cutoff-1 by omega)
  have cd : (0:ℚ)<I.capD := by exact_mod_cast den
  have powd := pow_pos rt' c
  have unitEq : B I.cutoff = ((I.cutoff+1:ℕ):ℚ)/((I.cutoff-1:ℕ):ℚ) := by
    simp [B,Nat.cast_sub (show 1≤I.cutoff by omega)]
  rw [unitEq,div_pow] at u
  have qlt : (h:ℚ)*d*((I.cutoff-1:ℕ):ℚ)^c*I.capD <
      (n:ℚ)*((I.cutoff+1:ℕ):ℚ)^c*I.capN*windowscale := by
    field_simp at u
    linarith only [u]
  have ult : h*d*(I.cutoff-1)^c*I.capD < n*(I.cutoff+1)^c*I.capN*windowscale := by exact_mod_cast qlt
  change decide ((productPair Q).1*(I.cutoff+1)^c*I.capN*windowscale≤h*(productPair Q).2*(I.cutoff-1)^c*I.capD)=false
  rw [eq]
  exact decide_eq_false (Nat.not_le_of_gt ult)
end JointListKernel

#print axioms JointListKernel.rootLowHit_false
