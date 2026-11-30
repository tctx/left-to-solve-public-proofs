import K19Weighted325146Data
import K19WeightedExamples
import K19WeightedFrozen
namespace K19Weighted325146
open K19FrozenPrefix K19WeightedExamples
set_option maxRecDepth 250000
set_option maxHeartbeats 0
def weight := units 10000000000000 rows325146
theorem accepted : K19WeightedTerminal.rootCover weight input (JointListKernel.empty input.pool) groups trace=true :=
  K19WeightedFrozen.checked weight input rfl rfl (by decide) (by decide) groups trace (by decide +kernel)
#print axioms accepted
end K19Weighted325146
