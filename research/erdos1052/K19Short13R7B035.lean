import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1644 : Closed I LiteralKeys.keys13 state1644 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short7
