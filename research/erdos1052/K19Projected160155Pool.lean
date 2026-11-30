import K19Projected160155Data
import K19FineCensus44Data

namespace K19Projected160155
open JointListKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem inventory_values : pool.map Label.value = K19LeanCensus.kept K19FineCensus44.cfg := by
  decide +kernel
#print axioms inventory_values
end K19Projected160155
