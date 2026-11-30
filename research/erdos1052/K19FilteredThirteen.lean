import K19Partial11Ranges
import K19Index13

namespace Frozen13RangeFilter
open K19Middle K19Middle.Frozen13
open Frozen11RangeFilter (prune countWhere contained)
set_option maxHeartbeats 0
set_option maxRecDepth 65000
def ratios : List (Nat × Nat × Nat × Nat) := [(131584, 78109, 2097152, 1766953),(8623489024, 7263943783, 32, 19),(2097152, 1766953, 131584, 78109),(8421376, 7329913, 32768, 18829),(1024, 991, 269484032, 139268347),(4112, 4111, 67108864, 33572107)]
def pick (a b : Nat) := ratios.all fun v =>
  high false b * v.2.1 ≤ v.1 * ws || high true a * v.2.2.2 ≤ v.2.2.1 * ws
def selected := prune pick LiteralKeys.keys13
theorem counted : countWhere pick LiteralKeys.keys13=42 := by decide +kernel
theorem close6 : K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [false,true,true,false]) := ⟨.close,by decide +kernel⟩
theorem close8 : K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [true,false,false,false]) := ⟨.close,by decide +kernel⟩
theorem close9 : K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [true,false,false,true]) := ⟨.close,by decide +kernel⟩
theorem close10 : K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [true,false,true,false]) := ⟨.close,by decide +kernel⟩
theorem close13 : K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [true,true,false,true]) := ⟨.close,by decide +kernel⟩
theorem close14 : K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [true,true,true,false]) := ⟨.close,by decide +kernel⟩
#print axioms counted
#print axioms close14
end Frozen13RangeFilter
