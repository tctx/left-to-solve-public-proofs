import K19Partial11Ranges
import K19Index13

namespace Frozen13Ranges65
open K19Middle K19Middle.Frozen13
open Frozen11RangeFilter (prune countWhere contained)
set_option maxHeartbeats 0
set_option maxRecDepth 65000
def ratios : List (Nat × Nat × Nat × Nat) := [(8623489024, 7263943783, 32, 19)]
def pick (a b : Nat) := ratios.all fun v =>
  high false b * v.2.1 ≤ v.1 * ws || high true a * v.2.2.2 ≤ v.2.2.1 * ws
def selected := prune pick LiteralKeys.keys13
theorem counted : countWhere pick LiteralKeys.keys13=65 := by decide +kernel
theorem close8 : K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [true,false,false,false]) := ⟨.close,by decide +kernel⟩
#print axioms counted
#print axioms close8
end Frozen13Ranges65
