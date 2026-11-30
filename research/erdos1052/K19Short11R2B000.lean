import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node2 : Closed I LiteralKeys.keys11 state2 :=
  Indexed.check _ (.split 8221 .close (.split 16447 .close (.split 19531 .close .close (.invalid true)) .close) (.invalid true)) (by decide +kernel)
theorem node15 : Closed I LiteralKeys.keys11 state15 :=
  Indexed.check _ .close (by decide +kernel)
theorem node17 : Closed I LiteralKeys.keys11 state17 :=
  Indexed.check _ .close (by decide +kernel)
theorem node19 : Closed I LiteralKeys.keys11 state19 :=
  Indexed.check _ .close (by decide +kernel)
theorem node22 : Closed I LiteralKeys.keys11 state22 :=
  Indexed.check _ (.split 262111 (.split 263167 .close .close .close) (.split 263167 .close (.split 524287 .close .close .close) (.split 524287 .close .close .close)) (.invalid true)) (by decide +kernel)
theorem node39 : Closed I LiteralKeys.keys11 state39 :=
  Indexed.check _ (.split 263167 .close (.split 524287 .close .close .close) (.split 524287 .close .close .close)) (by decide +kernel)
theorem node50 : Closed I LiteralKeys.keys11 state50 :=
  Indexed.check _ (.split 524287 .close .close .close) (by decide +kernel)
theorem node55 : Closed I LiteralKeys.keys11 state55 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close .close .close) (.split 528391 .close .close .close)) (by decide +kernel)
end K19Middle.Frozen11.Short2
