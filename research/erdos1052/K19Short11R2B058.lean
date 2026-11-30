import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node4521 : Closed I LiteralKeys.keys11 state4521 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4523 : Closed I LiteralKeys.keys11 state4523 :=
  Indexed.check _ (.split 2096893 (.split 2113567 .close .close (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true))) (.invalid false) (.split 2113567 (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) (.split 4074991 (.split 4194271 .close (.invalid false) .close) (.invalid false) .close) .close)) (by decide +kernel)
theorem node4551 : Closed I LiteralKeys.keys11 state4551 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node4552 : Closed I LiteralKeys.keys11 state4552 :=
  Indexed.check _ (.split 2096893 (.split 2113567 (.split 4194271 .close (.invalid false) .close) (.split 4194271 .close (.invalid false) .close) .close) (.invalid false) .close) (by decide +kernel)
theorem node4565 : Closed I LiteralKeys.keys11 state4565 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node4567 : Closed I LiteralKeys.keys11 state4567 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4568 : Closed I LiteralKeys.keys11 state4568 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node4571 : Closed I LiteralKeys.keys11 state4571 :=
  Indexed.check _ (.split 2096893 .close (.invalid false) (.split 2113567 .close .close (.split 2499967 .close (.split 4999933 .close (.split 16777183 (.split 16842751 .close .close .close) .close (.invalid true)) (.invalid true)) (.invalid true)))) (by decide +kernel)
end K19Middle.Frozen11.Short2
