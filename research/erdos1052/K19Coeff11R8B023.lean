import K19Index11
import K19Coeff11R8States
namespace K19Middle.Frozen11.Coeff8
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node5059 : Closed I LiteralKeys.keys11 state5059 :=
  Indexed.check _ .close (by decide +kernel)
theorem node5061 : Closed I LiteralKeys.keys11 state5061 :=
  Indexed.check _ .close (by decide +kernel)
theorem node5062 : Closed I LiteralKeys.keys11 state5062 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node5064 : Closed I LiteralKeys.keys11 state5064 :=
  Indexed.check _ .close (by decide +kernel)
theorem node5067 : Closed I LiteralKeys.keys11 state5067 :=
  Indexed.check _ (.split 262111 (.split 263167 .close .close .close) (.invalid false) (.split 263167 .close (.split 524221 .close (.invalid false) (.split 524287 .close .close .close)) (.split 524221 (.split 524287 .close .close .close) (.invalid false) (.split 524287 .close .close .close)))) (by decide +kernel)
theorem node5093 : Closed I LiteralKeys.keys11 state5093 :=
  Indexed.check _ (.split 263167 .close (.split 524287 .close .close .close) (.split 524287 .close .close .close)) (by decide +kernel)
theorem node5103 : Closed I LiteralKeys.keys11 state5103 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node5105 : Closed I LiteralKeys.keys11 state5105 :=
  Indexed.check _ (.split 524221 .close (.invalid false) (.split 524287 .close .close .close)) (by decide +kernel)
end K19Middle.Frozen11.Coeff8
