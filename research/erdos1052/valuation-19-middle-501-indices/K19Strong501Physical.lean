import K19Physical11Ranges
import K19Paired11R6PackedPlacement
import K19Nine11Ranges
import K19Whole11R7PackedPlacement
import K19Strong501Indices
import K19Combined681Physical
import K19FilteredThirteenFourPhysical

/-! Physical 10¹¹ exclusions supplied by nine checked placements. -/
namespace ConcreteNine11
open K19Middle K19Middle.Frozen11 Official1783Nineteen Frozen11NineRangeFilter
open ConcreteFrozen11 (Placement realized)
open private ConcreteFrozen11.exclude_two_keys from K19Physical11Ranges
set_option maxHeartbeats 0
set_option maxRecDepth 70000
theorem placements_for_ranges (a b c d : Bool) :
    Placement a b c d ∨
      K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [a,b,c,d]) := by
  cases a <;> cases b <;> cases c <;> cases d
  · exact Or.inr close0
  · exact Or.inl (Or.inr Paired1.placements.1)
  · exact Or.inl (Or.inl Short2.placed_root)
  · exact Or.inl (Or.inr Whole3.placed_root)
  · exact Or.inr close4
  · exact Or.inr close5
  · exact Or.inl (Or.inr Paired6.placements.1)
  · exact Or.inl (Or.inr Whole7.placed_root)
  · exact Or.inl (Or.inl Coeff8.node0)
  · exact Or.inl (Or.inr Paired6.placements.2)
  · exact Or.inr close10
  · exact Or.inr close11
  · exact Or.inr close12
  · exact Or.inr close13
  · exact Or.inl (Or.inr Paired1.placements.2)
  · exact Or.inl (Or.inr Whole15.placed_root)

theorem rejects_535 : Rejects selected := by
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

#print axioms rejects_535
end ConcreteNine11

/-! Explicit physical and registered-child survivor lists for the two stronger cutoffs. -/
namespace K19Middle501
open K19Middle Official1783Nineteen
open private Official1783Nineteen.from_products from K19ChildTargets

theorem physical_among_501 {P T a e d} (p : Physical P T a e d) : d∈retained := by
  apply keep (K19MiddleCombined.physical_index_among_681 p)
  intro old
  rcases Bool.or_eq_true_iff.mp (extra_hit old) with h|h
  · exact ConcreteNine11.rejects_535 p h
  · exact ConcreteFiltered13Four.rejects_53 p h

theorem registered_from_480
    (clear : ∀ d∈bulkIndices, ∀{P T a e}, Physical P T a e d → False) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R3.H2 := by
  intro a e P T d pr bal core sub edge dl du outside window
  have actual := Official1783Nineteen.from_products pr bal core sub edge dl du window
  apply clear d _ actual
  apply List.mem_filter.mpr
  refine ⟨physical_among_501 actual,?_⟩
  change d∉K19MiddleCombined.fine at outside
  simpa using outside
#print axioms physical_among_501
#print axioms registered_from_480
end K19Middle501
