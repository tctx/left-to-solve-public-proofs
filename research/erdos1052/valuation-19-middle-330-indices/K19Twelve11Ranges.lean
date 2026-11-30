import K19Partial11Ranges

/-! Twelve checked placements leave four compulsory orientations. -/
namespace Frozen11TwelveRangeFilter
open K19Middle K19Middle.Frozen11
open Frozen11RangeFilter (prune countWhere)
set_option maxRecDepth 65000
set_option maxHeartbeats 0
def ratios : List (Nat × Nat × Nat × Nat) := [(32768, 18829, 8421376, 7329913), (8421376, 7329913, 32768, 18829), (4210688, 4074001, 65536, 33877), (1024, 991, 269484032, 139268347)]
def pick (a b : Nat) := ratios.all fun v =>
  high false b * v.2.1 ≤ v.1 * ws || high true a * v.2.2.2 ≤ v.2.2.1 * ws
def selected := prune pick LiteralKeys.keys11
theorem count : countWhere pick LiteralKeys.keys11=691 := by decide +kernel
theorem close5 :
    K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [false,true,false,true]) :=
  ⟨.close,by decide +kernel⟩
theorem close10 :
    K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [true,false,true,false]) :=
  ⟨.close,by decide +kernel⟩
theorem close12 :
    K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [true,true,false,false]) :=
  ⟨.close,by decide +kernel⟩
theorem close13 :
    K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [true,true,false,true]) :=
  ⟨.close,by decide +kernel⟩
#print axioms count
end Frozen11TwelveRangeFilter
