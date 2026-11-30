import K19WholeTraceKernel
import K19Index13
namespace K19Middle.Frozen13.WholeSample
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def state_upper := (Fragments.next I (Fragments.next I (Fragments.next I (rootState [false,true,true,true]) 7927 none) 8191 none) 8221 none)
theorem mass_upper : K19WholeTrace.run I LiteralKeys.keys13 Coefficient.tree Indexed.table state_upper .upper=true := by decide +kernel
#print axioms mass_upper
def state_lower := (Fragments.next I (Fragments.next I (Fragments.next I (rootState [false,true,true,true]) 7927 (some true)) 8191 (some false)) 8221 (some true))
theorem mass_lower : K19WholeTrace.run I LiteralKeys.keys13 Coefficient.tree Indexed.table state_lower .lower=true := by decide +kernel
#print axioms mass_lower
end K19Middle.Frozen13.WholeSample
