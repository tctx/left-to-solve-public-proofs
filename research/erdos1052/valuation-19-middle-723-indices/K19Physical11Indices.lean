import K19Physical11Ranges
import K19Partial11Indices

/-! Read the 723 surviving indices back into the exact physical problem. -/
namespace ConcreteFrozen11
open K19Middle Official1783Nineteen Frozen11RangeFilter
/-- Every physical support from the registered assumptions has one of just 723 indices. -/
theorem index_among_723 {P T a e d} (actual : Physical P T a e d) :
    d∈keptIndices := by
  exact is_kept (physical_index actual) (fun h=>rejects_368 actual (indices_hit h))
#print axioms index_among_723
end ConcreteFrozen11
