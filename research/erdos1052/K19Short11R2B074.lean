import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node5688 : Closed I LiteralKeys.keys11 state5688 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node5689 : Closed I LiteralKeys.keys11 state5689 :=
  Indexed.check _ (.split 524287 (.split 528391 (.split 2029567 .close (.invalid false) (.split 2113567 .close .close (.split 2499967 .close (.split 4194271 .close (.split 4999933 (.split 16842751 .close .close .close) .close (.invalid true)) (.invalid true)) (.invalid true)))) .close .close) .close .close) (by decide +kernel)
theorem node5717 : Closed I LiteralKeys.keys11 state5717 :=
  Indexed.check _ .close (by decide +kernel)
theorem node5718 : Closed I LiteralKeys.keys11 state5718 :=
  Indexed.check _ (.split 528391 .close .close (.split 1048447 (.split 2029567 .close (.invalid false) (.split 2113567 .close .close .close)) (.invalid false) (.split 2029567 (.split 2096893 (.split 4074991 (.split 2113567 .close .close .close) (.invalid false) .close) (.invalid false) .close) (.invalid false) .close))) (by decide +kernel)
theorem node5744 : Closed I LiteralKeys.keys11 state5744 :=
  Indexed.check _ (.split 2029567 .close (.invalid false) .close) (by decide +kernel)
theorem node5748 : Closed I LiteralKeys.keys11 state5748 :=
  Indexed.check _ .close (by decide +kernel)
theorem node5750 : Closed I LiteralKeys.keys11 state5750 :=
  Indexed.check _ (.split 2113567 .close (.split 2029567 .close (.invalid false) .close) .close) (by decide +kernel)
theorem node5757 : Closed I LiteralKeys.keys11 state5757 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
end K19Middle.Frozen11.Short2
