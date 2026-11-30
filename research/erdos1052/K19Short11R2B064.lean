import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node4968 : Closed I LiteralKeys.keys11 state4968 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4969 : Closed I LiteralKeys.keys11 state4969 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node4974 : Closed I LiteralKeys.keys11 state4974 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4976 : Closed I LiteralKeys.keys11 state4976 :=
  Indexed.check _ (.split 2113567 (.split 4194271 .close (.invalid false) (.split 16842751 .close .close .close)) (.split 2499967 .close (.split 4999933 (.split 29212543 (.split 16842751 .close .close .close) .close (.invalid true)) .close (.invalid true)) (.invalid true)) (.split 4074991 (.split 4194271 (.split 16842751 .close .close .close) (.invalid false) .close) (.invalid false) .close)) (by decide +kernel)
theorem node5007 : Closed I LiteralKeys.keys11 state5007 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node5008 : Closed I LiteralKeys.keys11 state5008 :=
  Indexed.check _ (.split 2113567 (.split 4194271 (.split 16842751 .close .close .close) (.invalid false) .close) (.split 2499967 .close .close (.invalid true)) .close) (by decide +kernel)
theorem node5021 : Closed I LiteralKeys.keys11 state5021 :=
  Indexed.check _ (.split 2029567 .close (.invalid false) (.split 2113567 .close .close (.split 4194271 .close (.invalid false) .close))) (by decide +kernel)
theorem node5035 : Closed I LiteralKeys.keys11 state5035 :=
  Indexed.check _ (.split 4074991 .close (.invalid false) (.split 4194271 .close (.invalid false) (.split 16842751 .close .close .close))) (by decide +kernel)
end K19Middle.Frozen11.Short2
