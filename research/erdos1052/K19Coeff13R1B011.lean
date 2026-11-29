import K19Index13
import K19Coeff13R1States
namespace K19Middle.Frozen13.Coeff1
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1489 : Closed I LiteralKeys.keys13 state1489 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1490 : Closed I LiteralKeys.keys13 state1490 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1491 : Closed I LiteralKeys.keys13 state1491 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen13.Coeff1
