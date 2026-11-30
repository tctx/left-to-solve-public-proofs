import K19Whole13R10PackedPlacement
import K19Whole13R13PackedPlacement
import K19Whole13R14PackedPlacement
import K19Paired13R3PackedPlacement
import K19Short13R0Placement
import K19Coeff13R1Proof
import K19Short13R2Placement
import K19Paired13R4Placement
import K19Tagged13R5Proof
import K19Short13R7Placement
import K19Short13R15Placement
import K19Cut13Ranges65
import K19FilteredThirteenPhysical
import K19Paired13R6PackedPlacement
import K19JoinedBulk
import K19Physical11Ranges
import K19Paired11R6PackedPlacement
import K19Twelve11Ranges
import K19Paired11R4PackedPlacement
import K19Whole11R0PackedPlacement
import K19Whole11R7PackedPlacement
import K19Strong330Indices
import K19Strong501Physical

namespace Concrete13Ranges65
open Finset JointSearch JointListKernel K19Middle K19Middle.Frozen13
open K19Middle.Bits K19Middle.Eager K19Middle.Fragments Official1783Nineteen
open Official1783Nineteen.Shallow Frozen13Ranges65
open private K19WholeTrace.run_at from K19WholePlacementBridge
open private Official1783Nineteen.Shallow.common from K19ShallowBoth
set_option maxHeartbeats 0
set_option maxRecDepth 70000

def Placement (a b c d : Bool) :=
  let x := rootState [a,b,c,d]
  Closed I LiteralKeys.keys13 x ∨ K19WholeTrace.Checked I LiteralKeys.keys13 Coefficient.tree Indexed.table x

theorem placements_for_ranges (a b c d : Bool) :
    Placement a b c d ∨ K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [a,b,c,d]) := by
  cases a <;> cases b <;> cases c <;> cases d
  · exact Or.inl (Or.inl Short0.placed_root)
  · exact Or.inl (Or.inl Coeff1.node0)
  · exact Or.inl (Or.inl Short2.placed_root)
  · exact Or.inl (Or.inr Paired3.placements.1)
  · exact Or.inl (Or.inr Paired4.placements.1)
  · exact Or.inl (Or.inl Tagged5.node0)
  · exact Or.inl (Or.inr Paired6.placements.1)
  · exact Or.inl (Or.inl Short7.placed_root)
  · exact Or.inr close8
  · exact Or.inl (Or.inr Paired6.placements.2)
  · exact Or.inl (Or.inr Whole10.placed_root)
  · exact Or.inl (Or.inr Paired4.placements.2)
  · exact Or.inl (Or.inr Paired3.placements.2)
  · exact Or.inl (Or.inr Whole13.placed_root)
  · exact Or.inl (Or.inr Whole14.placed_root)
  · exact Or.inl (Or.inl Short15.placed_root)
open private ConcreteFiltered13.exclude_two_keys from K19FilteredThirteenPhysical
theorem rejects_65 : Rejects selected := by
  intro P T a e d actual selectedHit
  let k := indexKey d
  let J := atKey I k
  have hit : selected.has k = true := selectedHit
  have fullHit : LiteralKeys.keys13.has k = true := Frozen11RangeFilter.contained pick _ k hit
  have represented : PhysicalGraph.Realized I (fibreSide P T) d := by
    let act := actual
    refine shallow_realized (I:=Frozen13.I) K19MiddleRows.aboveOK K19MiddleRows.clashOK
      (by decide) (by decide) (by decide) JointClosedCut.smooth_10000000000000 ?_ ?_ ?_ ?_ act
    · exact JointListed1783.projected10000000000000
    · exact fun _ h=>Official1783Nineteen.Shallow.common ▸ h
    · exact fun _ _ h=>K19MaskProjection.hit_trim 1240 Frozen13.above (Shared.bigLabels _ h)
    · exact fun _ _ h=>K19MaskProjection.hit_trim 1240 Frozen13.clash (Shared.bigLabels _ h)
  obtain ⟨W,sides,start,assigned⟩ := represented
  have total := total_of_balance actual W sides (by change 2≤I.cutoff; decide) (by change 0<I.capD; decide) JointClosedCut.smooth_10000000000000
  apply ConcreteFiltered13.exclude_two_keys W total start assigned Coefficient.shape Indexed.table Coefficient.labels Indexed.valid
    (by decide) (by decide) (by decide) hit fullHit
  rw [Coefficient.annotated]
  exact placements_for_ranges

#print axioms rejects_65
end Concrete13Ranges65

/- Physical 10¹¹ exclusions supplied by twelve checked placements. -/
namespace ConcreteTwelve11
open K19Middle K19Middle.Frozen11 Official1783Nineteen Frozen11TwelveRangeFilter
open ConcreteFrozen11 (Placement realized)
open private ConcreteFrozen11.exclude_two_keys from K19Physical11Ranges
set_option maxHeartbeats 0
set_option maxRecDepth 70000
theorem placements_for_ranges (a b c d : Bool) :
    Placement a b c d ∨
      K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [a,b,c,d]) := by
  cases a <;> cases b <;> cases c <;> cases d
  · exact Or.inl (Or.inr Whole0.placed_root)
  · exact Or.inl (Or.inr Paired1.placements.1)
  · exact Or.inl (Or.inl Short2.placed_root)
  · exact Or.inl (Or.inr Whole3.placed_root)
  · exact Or.inl (Or.inr Paired4.placements.1)
  · exact Or.inr close5
  · exact Or.inl (Or.inr Paired6.placements.1)
  · exact Or.inl (Or.inr Whole7.placed_root)
  · exact Or.inl (Or.inl Coeff8.node0)
  · exact Or.inl (Or.inr Paired6.placements.2)
  · exact Or.inr close10
  · exact Or.inl (Or.inr Paired4.placements.2)
  · exact Or.inr close12
  · exact Or.inr close13
  · exact Or.inl (Or.inr Paired1.placements.2)
  · exact Or.inl (Or.inr Whole15.placed_root)

theorem rejects_691 : Rejects selected := by
  intro P T a e d actual selectedHit
  let k := indexKey d
  have hit : selected.has k = true := selectedHit
  have fullHit : LiteralKeys.keys11.has k = true := Frozen11RangeFilter.contained pick _ k hit
  obtain ⟨W,sides,start,assigned⟩ := realized actual
  have total := total_of_balance actual W sides (by change 2≤I.cutoff; decide)
    (by change 0<I.capD; decide) JointClosedCut.smooth_100000000000
  apply ConcreteFrozen11.exclude_two_keys W total start assigned Coefficient.shape Indexed.table Coefficient.labels Indexed.valid
    (by decide) (by decide) (by decide) hit fullHit
  rw [Coefficient.annotated]
  exact placements_for_ranges

#print axioms rejects_691
end ConcreteTwelve11

/- Explicit physical and registered-child survivor lists for the two stronger cutoffs. -/
namespace K19Middle330
open K19Middle Official1783Nineteen
open private Official1783Nineteen.from_products from K19ChildTargets

theorem physical_among_330 {P T a e d} (p : Physical P T a e d) : d∈retained := by
  apply keep (K19Middle501.physical_among_501 p)
  intro old
  rcases Bool.or_eq_true_iff.mp (extra_hit old) with h|h
  · exact ConcreteTwelve11.rejects_691 p h
  · exact Concrete13Ranges65.rejects_65 p h

theorem registered_from_309
    (clear : ∀ d∈bulkIndices, ∀{P T a e}, Physical P T a e d → False) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R3.H2 := by
  intro a e P T d pr bal core sub edge dl du outside window
  have actual := Official1783Nineteen.from_products pr bal core sub edge dl du window
  apply clear d _ actual
  apply List.mem_filter.mpr
  refine ⟨physical_among_330 actual,?_⟩
  change d∉K19MiddleCombined.fine at outside
  simpa using outside
#print axioms physical_among_330
#print axioms registered_from_309
end K19Middle330
