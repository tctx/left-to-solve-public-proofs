import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node4477 : Closed I LiteralKeys.keys11 state4477 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4478 : Closed I LiteralKeys.keys11 state4478 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node4479 : Closed I LiteralKeys.keys11 state4479 :=
  Indexed.check _ (.split 524287 (.split 528391 (.split 2029567 .close (.invalid false) (.split 2113567 .close .close (.split 4194271 .close (.invalid false) .close))) .close .close) .close .close) (by decide +kernel)
theorem node4495 : Closed I LiteralKeys.keys11 state4495 :=
  Indexed.check _ (.split 524221 (.split 524287 (.split 528391 .close .close .close) (.split 528391 .close .close .close) .close) (.invalid false) .close) (by decide +kernel)
theorem node4511 : Closed I LiteralKeys.keys11 state4511 :=
  Indexed.check _ (.split 528391 .close .close .close) (by decide +kernel)
theorem node4516 : Closed I LiteralKeys.keys11 state4516 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4518 : Closed I LiteralKeys.keys11 state4518 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4519 : Closed I LiteralKeys.keys11 state4519 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
end K19Middle.Frozen11.Short2
