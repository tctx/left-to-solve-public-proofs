import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node6410 : Closed I LiteralKeys.keys11 state6410 :=
  Indexed.check _ (.split 2029567 .close (.invalid false) .close) (by decide +kernel)
theorem node6414 : Closed I LiteralKeys.keys11 state6414 :=
  Indexed.check _ (.split 1048447 (.split 2029567 (.split 2113567 .close (.split 2499967 .close .close (.invalid true)) (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true))) (.invalid false) (.split 4194271 (.split 2113567 .close .close .close) (.invalid false) .close)) (.invalid false) .close) (by decide +kernel)
theorem node6439 : Closed I LiteralKeys.keys11 state6439 :=
  Indexed.check _ (.split 2499967 (.split 2113567 .close .close .close) .close (.invalid true)) (by decide +kernel)
theorem node6447 : Closed I LiteralKeys.keys11 state6447 :=
  Indexed.check _ (.split 1048447 (.split 1048573 (.split 2029567 (.split 2113567 (.split 4074991 .close (.invalid false) (.split 4194271 .close (.invalid false) .close)) (.split 2499967 .close .close (.invalid true)) (.split 4074991 (.split 4194271 .close (.invalid false) .close) (.invalid false) .close)) (.invalid false) (.split 4194271 (.split 2113567 .close .close .close) (.invalid false) .close)) .close (.invalid true)) (.invalid false) .close) (by decide +kernel)
theorem node6481 : Closed I LiteralKeys.keys11 state6481 :=
  Indexed.check _ .close (by decide +kernel)
theorem node6482 : Closed I LiteralKeys.keys11 state6482 :=
  Indexed.check _ .close (by decide +kernel)
theorem node6483 : Closed I LiteralKeys.keys11 state6483 :=
  Indexed.check _ (.split 528391 (.split 2113567 (.split 2499967 .close .close (.invalid true)) .close (.split 2499967 .close .close (.invalid true))) .close .close) (by decide +kernel)
theorem node6497 : Closed I LiteralKeys.keys11 state6497 :=
  Indexed.check _ (.split 528391 (.split 1048447 .close (.invalid false) (.split 2113567 .close (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) .close)) .close (.split 1048447 (.split 2113567 .close (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) .close) (.invalid false) .close)) (by decide +kernel)
end K19Middle.Frozen11.Short2
