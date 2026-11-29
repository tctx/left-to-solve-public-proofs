import K19Index13
import K19Coeff13R1States
namespace K19Middle.Frozen13.Coeff1
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node832 : Closed I LiteralKeys.keys13 state832 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node833 : Closed I LiteralKeys.keys13 state833 :=
  Indexed.check _ .close (by decide +kernel)
theorem node834 : Closed I LiteralKeys.keys13 state834 :=
  Indexed.check _ (.split 2113567 (.split 2499943 (.split 2509861 .close .close (.invalid true)) .close (.invalid true)) .close .close) (by decide +kernel)
theorem node844 : Closed I LiteralKeys.keys13 state844 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node845 : Closed I LiteralKeys.keys13 state845 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node846 : Closed I LiteralKeys.keys13 state846 :=
  Indexed.check _ .close (by decide +kernel)
theorem node847 : Closed I LiteralKeys.keys13 state847 :=
  Indexed.check _ .close (by decide +kernel)
theorem node848 : Closed I LiteralKeys.keys13 state848 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Coeff1
