import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node3364 : Closed I LiteralKeys.keys11 state3364 :=
  Indexed.check _ .close (by decide +kernel)
theorem node3366 : Closed I LiteralKeys.keys11 state3366 :=
  Indexed.check _ (.split 2029567 (.split 2113567 .close (.split 4074991 .close (.invalid false) (.split 16777183 (.split 16842751 .close .close .close) (.invalid false) .close)) (.split 4074991 (.split 16842751 .close .close .close) (.invalid false) .close)) (.invalid false) (.split 2113567 (.split 16777183 (.split 16842751 .close .close .close) (.invalid false) .close) (.split 2499967 .close .close (.invalid true)) .close)) (by decide +kernel)
theorem node3400 : Closed I LiteralKeys.keys11 state3400 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node3401 : Closed I LiteralKeys.keys11 state3401 :=
  Indexed.check _ .close (by decide +kernel)
theorem node3402 : Closed I LiteralKeys.keys11 state3402 :=
  Indexed.check _ (.split 2499967 (.split 2113567 (.split 16842751 .close .close .close) .close (.split 16842751 .close .close .close)) .close (.invalid true)) (by decide +kernel)
theorem node3415 : Closed I LiteralKeys.keys11 state3415 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node3419 : Closed I LiteralKeys.keys11 state3419 :=
  Indexed.check _ (.split 524287 .close .close .close) (by decide +kernel)
theorem node3424 : Closed I LiteralKeys.keys11 state3424 :=
  Indexed.check _ (.split 528391 .close .close .close) (by decide +kernel)
end K19Middle.Frozen11.Short2
