import K19Tagged13R5States
import K19TaggedNoHash
namespace K19Middle.Frozen13.Tagged5
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1701 : Closed I LiteralKeys.keys13 state1701 :=
  TaggedList.closed 8 _ _ _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen13.Tagged5
