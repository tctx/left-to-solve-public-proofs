import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node6525 : Closed I LiteralKeys.keys11 state6525 :=
  Indexed.check _ .close (by decide +kernel)
theorem node6526 : Closed I LiteralKeys.keys11 state6526 :=
  Indexed.check _ (.split 528391 (.split 1048447 (.split 2113567 .close (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) .close) (.invalid false) .close) .close .close) (by decide +kernel)
theorem node6542 : Closed I LiteralKeys.keys11 state6542 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node6545 : Closed I LiteralKeys.keys11 state6545 :=
  Indexed.check _ (.split 524287 (.split 528391 .close .close (.split 2113567 .close (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) .close)) .close (.split 528391 (.split 2113567 .close (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) .close) .close .close)) (by decide +kernel)
theorem node6573 : Closed I LiteralKeys.keys11 state6573 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node6574 : Closed I LiteralKeys.keys11 state6574 :=
  Indexed.check _ (.split 524287 (.split 528391 (.split 2113567 .close (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) .close) .close .close) .close .close) (by decide +kernel)
theorem node6590 : Closed I LiteralKeys.keys11 state6590 :=
  Indexed.check _ .close (by decide +kernel)
theorem node6591 : Closed I LiteralKeys.keys11 state6591 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen11.Short2
