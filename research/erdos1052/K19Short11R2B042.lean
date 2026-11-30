import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node3429 : Closed I LiteralKeys.keys11 state3429 :=
  Indexed.check _ .close (by decide +kernel)
theorem node3431 : Closed I LiteralKeys.keys11 state3431 :=
  Indexed.check _ .close (by decide +kernel)
theorem node3432 : Closed I LiteralKeys.keys11 state3432 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node3434 : Closed I LiteralKeys.keys11 state3434 :=
  Indexed.check _ .close (by decide +kernel)
theorem node3437 : Closed I LiteralKeys.keys11 state3437 :=
  Indexed.check _ (.split 2113567 .close .close (.split 16842751 .close .close .close)) (by decide +kernel)
theorem node3444 : Closed I LiteralKeys.keys11 state3444 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node3445 : Closed I LiteralKeys.keys11 state3445 :=
  Indexed.check _ (.split 2113567 (.split 16842751 .close .close .close) (.split 2499967 .close (.split 4074991 (.split 4194271 .close (.split 4999933 (.split 16842751 .close .close .close) .close (.invalid true)) (.invalid true)) (.invalid false) (.split 4194271 (.split 4999933 (.split 16842751 .close .close .close) .close (.invalid true)) .close (.invalid true))) (.invalid true)) .close) (by decide +kernel)
theorem node3476 : Closed I LiteralKeys.keys11 state3476 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
end K19Middle.Frozen11.Short2
