import K19Coeff11R8States
namespace K19Middle.Frozen11.Coeff8
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node2 : Closed I LiteralKeys.keys11 state2 :=
  Coefficient.check _ (.split 8221 .close (.split 16447 .close .close .close) (.invalid true)) (by decide +kernel)
theorem node12 : Closed I LiteralKeys.keys11 state12 :=
  Coefficient.check _ .close (by decide +kernel)
theorem node14 : Closed I LiteralKeys.keys11 state14 :=
  Coefficient.check _ .close (by decide +kernel)
theorem node15 : Closed I LiteralKeys.keys11 state15 :=
  Coefficient.check _ (.invalid false) (by decide +kernel)
theorem node17 : Closed I LiteralKeys.keys11 state17 :=
  Coefficient.check _ .close (by decide +kernel)
theorem node20 : Closed I LiteralKeys.keys11 state20 :=
  Coefficient.check _ (.split 262111 (.split 263167 .close .close .close) (.split 263167 .close (.split 524221 (.split 524287 .close .close .close) (.split 524287 .close .close .close) (.invalid true)) (.split 524221 .close (.split 524287 .close .close .close) (.invalid true))) (.invalid true)) (by decide +kernel)
theorem node46 : Closed I LiteralKeys.keys11 state46 :=
  Coefficient.check _ (.split 263167 .close (.split 524287 .close .close .close) (.split 524287 .close .close .close)) (by decide +kernel)
theorem node57 : Closed I LiteralKeys.keys11 state57 :=
  Coefficient.check _ (.split 524221 (.split 524287 .close .close .close) (.split 524287 .close (.split 528391 .close .close .close) .close) (.invalid true)) (by decide +kernel)
end K19Middle.Frozen11.Coeff8
