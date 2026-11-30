import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node6592 : Closed I LiteralKeys.keys11 state6592 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node6593 : Closed I LiteralKeys.keys11 state6593 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node6594 : Closed I LiteralKeys.keys11 state6594 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node6595 : Closed I LiteralKeys.keys11 state6595 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node6598 : Closed I LiteralKeys.keys11 state6598 :=
  Indexed.check _ .close (by decide +kernel)
theorem node6600 : Closed I LiteralKeys.keys11 state6600 :=
  Indexed.check _ .close (by decide +kernel)
theorem node6602 : Closed I LiteralKeys.keys11 state6602 :=
  Indexed.check _ (.split 263167 .close (.split 524287 .close .close .close) .close) (by decide +kernel)
theorem node6610 : Closed I LiteralKeys.keys11 state6610 :=
  Indexed.check _ (.split 263167 (.split 524287 .close .close .close) (.split 524287 .close (.split 528391 .close .close .close) (.split 528391 .close .close .close)) (.split 524287 .close (.split 528391 .close (.split 2029567 .close (.invalid false) .close) .close) (.split 528391 .close (.split 2029567 .close (.invalid false) .close) .close))) (by decide +kernel)
end K19Middle.Frozen11.Short2
