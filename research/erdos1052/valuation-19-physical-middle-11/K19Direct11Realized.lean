import K19WholeFragments
import K19Direct11Rows
import K19PhysicalMixedCut
import K19Index11
import JointOuterBalanceCases

/-! Construct the actual closed-side graph for the middle 10¹¹ search,
using the established 1783 inventory and every certified pruning bit. -/
namespace ConcreteFrozen11
open Finset JointSearch JointListKernel JointListedMask JointOuterInventory K19Middle
open Official1783Nineteen
open private JointListed1783.indexMap from JointListed1783
set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem pool_values : Frozen11.pool.map Label.value = Arm1783.cutPool (10^11) := by decide +kernel
theorem label_indexed : indexed Frozen11.pool JointListed1783.indexMap=true := by decide +kernel

theorem realized {P T a e d} (actual : Physical P T a e d) :
    PhysicalGraph.Realized Frozen11.I (fibreSide P T) d := by
  refine PhysicalGraph.of_graph Frozen11.I (by decide) (by decide)
    JointClosedCut.smooth_100000000000 actual.primes actual.balance
    ((by decide +kernel : compulsoryLabels⊆mandatoryCore .present1783).trans actual.required)
    (F := fibreSide P T) ?_ ?_ ?_ ?_ actual.pos actual.upper ?_ ?_ JointListed1783.children Arm1783.edge_prime ?_ ?_
  · intro s
    cases s <;> simp [fibreSide,sdiff_subset,actual.subset]
  · intro s; cases s
    · exact sdiff_disjoint
    · exact disjoint_sdiff
  · intro p hp; by_cases ht : p∈T
    · exact ⟨true,ht⟩
    · exact ⟨false,mem_sdiff.mpr ⟨hp,ht⟩⟩
  · intro s p hp q hq hd
    cases s
    · exact mem_sdiff.mpr ⟨hq,fun h=>(mem_sdiff.mp hp).2 ((actual.closure p (mem_sdiff.mp hp).1 q hq hd).mpr h)⟩
    · exact (actual.closure p (actual.subset hp) q hq hd).mp hp
  · intro s
    have h := actual.near s
    have gap : Official1783Nineteen.radius ≤ JointSearch.radius := by norm_num [Official1783Nineteen.radius,JointSearch.radius]
    cases s <;> simp only [Bool.false_eq_true,if_false,if_true] at h ⊢ <;>
      exact ⟨(sub_le_sub_left gap _).trans_lt h.1,h.2.trans_le (add_le_add (le_refl _) gap)⟩
  · intro p hp small
    apply List.mem_map.mp
    change p∈Frozen11.pool.map Label.value
    rw [pool_values,Arm1783.cutPool,Arm1783.pool_eq]
    exact balance_coverage .present1783 actual.primes actual.balance actual.required (by decide) p hp small

  · intro X listed down v l hl lv bit
    exact JointListedMask.above label_indexed aboveOK listed down hl lv bit
  · intro X Y listed down unique v l hl vx ly bit
    exact JointListedMask.clash label_indexed clashOK listed down unique hl vx ly bit

def Placement (a b c d : Bool) :=
  let x := Frozen11.rootState [a,b,c,d]
  Fragments.Closed Frozen11.I LiteralKeys.keys11 x ∨
    K19WholeTrace.Checked Frozen11.I LiteralKeys.keys11 Frozen11.Coefficient.tree Frozen11.Indexed.table x

theorem reject (all : ∀a b c d,Placement a b c d) : Rejects LiteralKeys.keys11 := by
  refine physical_mixed_cut (I:=Frozen11.I) (fun p=>realized p) Frozen11.Coefficient.shape
    Frozen11.Indexed.table Frozen11.Coefficient.labels Frozen11.Indexed.valid (by decide) (by decide) (by decide)
    JointClosedCut.smooth_100000000000 ?_
  rw [Frozen11.Coefficient.annotated]
  exact all

#print axioms realized
#print axioms reject
end ConcreteFrozen11
