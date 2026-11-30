import K19Combined681Indices
import K19Physical11Indices
import K19FilteredThirteenPhysical

/-! Every physically admissible charge index in the 1783 branch belongs to a list of 681 indices. -/
namespace K19MiddleCombined
open private Official1783Nineteen.from_products from K19ChildTargets
open K19Middle Official1783Nineteen

theorem physical_index_among_681 {P T a e d} (actual : Physical P T a e d) :
    d ∈ retained := by
  apply List.mem_filter.mpr
  refine ⟨ConcreteFrozen11.index_among_723 actual,?_⟩
  have none : d ∉ extraIndices := fun h=>ConcreteFiltered13.rejects_42 actual (extra_hit h)
  simpa using none
/-- The exact registered middle child reduces to 660 explicit charge indices. -/
theorem registered_from_660
    (clear : ∀ d∈bulkIndices, ∀ {P T a e}, Physical P T a e d → False) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R3.H2 := by
  intro a e P T d pr bal core sub edge dl du outside window
  have actual := Official1783Nineteen.from_products pr bal core sub edge dl du window
  apply clear d _ actual
  apply List.mem_filter.mpr
  refine ⟨physical_index_among_681 actual,?_⟩
  change d ∉ fine at outside
  simpa using outside
#print axioms registered_from_660
#print axioms physical_index_among_681
end K19MiddleCombined
