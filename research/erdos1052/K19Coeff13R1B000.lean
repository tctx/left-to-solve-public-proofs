import K19Coeff13R1States
namespace K19Middle.Frozen13.Coeff1
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node2 : Closed I LiteralKeys.keys13 state2 :=
  Coefficient.check _ (.split 8221 .close (.invalid false) (.split 16447 .close .close .close)) (by decide +kernel)
theorem node9 : Closed I LiteralKeys.keys13 state9 :=
  Coefficient.check _ .close (by decide +kernel)
theorem node13 : Closed I LiteralKeys.keys13 state13 :=
  Coefficient.check _ .close (by decide +kernel)
theorem node15 : Closed I LiteralKeys.keys13 state15 :=
  Coefficient.check _ .close (by decide +kernel)
theorem node17 : Closed I LiteralKeys.keys13 state17 :=
  Coefficient.check _ .close (by decide +kernel)
theorem node18 : Closed I LiteralKeys.keys13 state18 :=
  Coefficient.check _ (.invalid false) (by decide +kernel)
theorem node20 : Closed I LiteralKeys.keys13 state20 :=
  Coefficient.check _ (.split 228223 (.split 262111 .close (.invalid false) (.split 263167 .close .close .close)) (.split 262111 .close (.invalid false) (.split 263167 .close .close (.split 524221 (.split 524287 .close .close (.split 528391 .close .close .close)) (.invalid false) (.split 524287 (.split 528391 .close .close .close) (.split 528391 .close .close .close) .close)))) (.invalid true)) (by decide +kernel)
theorem node54 : Closed I LiteralKeys.keys13 state54 :=
  Coefficient.check _ (.split 228223 (.split 262111 .close (.invalid false) (.split 263167 .close .close (.split 524221 (.split 524287 .close .close (.split 528391 .close .close .close)) (.invalid false) (.split 524287 (.split 528391 .close .close .close) .close .close)))) .close (.invalid true)) (by decide +kernel)
end K19Middle.Frozen13.Coeff1
