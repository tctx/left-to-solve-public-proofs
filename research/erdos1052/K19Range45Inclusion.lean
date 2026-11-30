import K19FineCensus44Data
import K19RangeCensus45From17592186044416Data
namespace K19RangeCensus45From17592186044416
open K19LeanCensus
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem previous : (kept cfg).take 1430 = kept K19FineCensus44.cfg := by decide +kernel
theorem includes {p : Nat} (h : p ∈ kept K19FineCensus44.cfg) : p ∈ kept cfg := by
  rw [← previous] at h
  exact List.mem_of_mem_take h
#print axioms includes
end K19RangeCensus45From17592186044416
