import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node5512 : Closed I LiteralKeys.keys11 state5512 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node5514 : Closed I LiteralKeys.keys11 state5514 :=
  Indexed.check _ (.split 528391 .close .close .close) (by decide +kernel)
theorem node5518 : Closed I LiteralKeys.keys11 state5518 :=
  Indexed.check _ (.split 528391 .close .close (.split 2029567 (.split 2113567 .close .close (.split 4074991 .close (.invalid false) .close)) (.invalid false) (.split 2113567 .close .close .close))) (by decide +kernel)
theorem node5535 : Closed I LiteralKeys.keys11 state5535 :=
  Indexed.check _ .close (by decide +kernel)
theorem node5536 : Closed I LiteralKeys.keys11 state5536 :=
  Indexed.check _ (.split 1048573 (.split 2113567 .close (.split 2029567 .close (.invalid false) .close) .close) (.invalid false) .close) (by decide +kernel)
theorem node5547 : Closed I LiteralKeys.keys11 state5547 :=
  Indexed.check _ (.split 2029567 .close (.invalid false) (.split 2113567 .close .close (.split 2499967 .close (.split 4194271 .close (.split 4999933 (.split 16842751 .close (.split 16777183 .close (.invalid false) (.split 64946143 .close (.invalid false) .close)) .close) .close (.invalid true)) (.invalid true)) (.invalid true)))) (by decide +kernel)
theorem node5572 : Closed I LiteralKeys.keys11 state5572 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node5573 : Closed I LiteralKeys.keys11 state5573 :=
  Indexed.check _ (.split 2029567 (.split 2113567 (.split 4074991 .close (.invalid false) .close) (.split 4074991 .close (.invalid false) .close) .close) (.invalid false) .close) (by decide +kernel)
end K19Middle.Frozen11.Short2
