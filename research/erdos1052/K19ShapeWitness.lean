import K19Middle8Data
import K19MiddleShape8
namespace K19Middle.Cut8
open JointListKernel K19Middle.Shape K19Middle.Bits

def shapeRoot0 := groups.foldl (clusterB (I 0) false) (initial (I 0))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
theorem shape_root_0 :
    ∃tr,K19Middle.verify (I 0) keys (toState (I 0) shapeRoot0) tr=true :=
  sound (I 0) keys Shape8.wire0 Shape8.depth0 0 shapeRoot0 (by decide +kernel)

#print axioms shape_root_0
end K19Middle.Cut8
