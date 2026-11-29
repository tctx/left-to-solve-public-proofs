import K19Physical
import K19Cut8Assignment
import K19SharedMiddleMasks
namespace Official1783Nineteen.Shallow
open Finset JointSearch JointOuterInventory JointListKernel K19Middle JointListedMask
open private JointListed1783.indexMap JointListed1783.index10000000000000 from JointListed1783

abbrev big := JointListKernel.Case1783.pool10000000000000
abbrev graph := JointListed1783.children
abbrev A := K19MaskProjection.trim 1240 Frozen13.above
abbrev C := K19MaskProjection.trim 1240 Frozen13.clash

theorem cutoff {I : Input} {keys : Keys}
    (aboveRows : Rows (aboveRow big graph JointListed1783.indexMap) A=true)
    (clashRows : Rows (clashRow big graph JointListed1783.indexMap) C=true)
    (cert : ∃tr, cover I keys (empty I.pool) K19Mandatory.groups tr=true)
    (low : 4111≤I.cutoff) (cap : I.cutoff≤(data .present1783).T) (den : 0<I.capD)
    (smooth : ∀{L : Finset ℕ}, (∀x∈L,I.cutoff<x) →
      (∀x∈L,∃k j:ℕ,1≤k ∧ x+1=2^k*257^j) → (∏x∈L,JointClosedCut.B x)≤(I.capN:ℚ)/I.capD)
    (values : I.pool.map Label.value=Arm1783.cutPool I.cutoff)
    (within : ∀l∈I.pool,l∈big)
    (am : ∀v l,l∈I.pool → (I.above.get v).testBit l.index=true → (A.get v).testBit l.index=true)
    (cm : ∀v l,l∈I.pool → (I.clash.get v).testBit l.index=true → (C.get v).testBit l.index=true) :
    Rejects keys := by
  intro P T a e d act
  have inventory (q : ℕ) (hq : q∈P) (le : q≤I.cutoff) : ∃l∈I.pool,l.value=q := by
    apply List.mem_map.mp
    rw [values,Arm1783.cutPool,Arm1783.pool_eq]
    exact balance_coverage .present1783 act.primes act.balance act.required cap q hq le
  have full {X : Finset ℕ} (listed : ∀p∈X,p∈I.pool.map Label.value) :
      ∀p∈X,p∈big.map Label.value := by
    intro p hp
    obtain ⟨l,mem,eq⟩ := List.mem_map.mp (listed p hp)
    exact List.mem_map.mpr ⟨l,within l mem,eq⟩
  refine reject_key_of_graph I keys cert low den smooth act.primes act.balance
    ((by decide +kernel : compulsoryLabels ⊆ mandatoryCore .present1783).trans act.required)
    (F:=fibreSide P T) ?_ ?_ ?_ ?_ act.pos act.upper ?_ inventory graph Arm1783.edge_prime ?_ ?_
  · intro s; cases s <;> simp [fibreSide,sdiff_subset,act.subset]
  · intro s; cases s
    · exact sdiff_disjoint
    · exact disjoint_sdiff
  · intro p hp
    by_cases ht : p∈T
    · exact ⟨true,ht⟩
    · exact ⟨false,mem_sdiff.mpr ⟨hp,ht⟩⟩
  · intro s p hp q hq hd
    cases s
    · exact mem_sdiff.mpr ⟨hq,fun h=>(mem_sdiff.mp hp).2 ((act.closure p (mem_sdiff.mp hp).1 q hq hd).mpr h)⟩
    · exact (act.closure p (act.subset hp) q hq hd).mp hp
  · intro s
    have h := act.near s
    have rad : radius≤JointSearch.radius := by norm_num [radius,JointSearch.radius]
    cases s <;> simp only [Bool.false_eq_true,if_false,if_true] at h ⊢ <;>
      exact ⟨(sub_le_sub_left rad _).trans_lt h.1,h.2.trans_le (add_le_add (le_refl _) rad)⟩
  · intro X listed closed v l hl lv hit
    exact JointListedMask.above JointListed1783.index10000000000000 aboveRows
      (full listed) closed (within l hl) lv (am v l hl hit)
  · intro X Y listed closed unique v l hl vx ly hit
    exact JointListedMask.clash JointListed1783.index10000000000000 clashRows
      (full listed) closed unique (within l hl) vx ly (cm v l hl hit)

#print axioms cutoff
end Official1783Nineteen.Shallow
