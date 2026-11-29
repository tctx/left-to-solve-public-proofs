import K19Frozen11
import K19Frozen13
import K19MaskProjection
namespace K19Middle.Shared
open JointListKernel K19MaskProjection
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem smallLabels : ∀l∈Frozen11.pool,l.index<369 := by decide +kernel
theorem bigLabels : ∀l∈Frozen13.pool,l.index<1240 := by decide +kernel
theorem ancestorMask : dominates 369 Frozen13.above Frozen11.above=true := by decide +kernel
theorem clashMask : dominates 369 Frozen13.clash Frozen11.clash=true := by decide +kernel

theorem ancestry {v : Nat} {l : Label} (hl : l∈Frozen11.pool)
    (hit : (Frozen11.above.get v).testBit l.index=true) :
    ((trim 1240 Frozen13.above).get v).testBit l.index=true :=
  hit_trim _ _ (Nat.lt_trans (smallLabels l hl) (by decide)) (transfer ancestorMask (smallLabels l hl) hit)

theorem conflicts {v : Nat} {l : Label} (hl : l∈Frozen11.pool)
    (hit : (Frozen11.clash.get v).testBit l.index=true) :
    ((trim 1240 Frozen13.clash).get v).testBit l.index=true :=
  hit_trim _ _ (Nat.lt_trans (smallLabels l hl) (by decide)) (transfer clashMask (smallLabels l hl) hit)
#print axioms ancestry
#print axioms conflicts
end K19Middle.Shared
