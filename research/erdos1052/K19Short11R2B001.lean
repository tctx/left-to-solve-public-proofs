import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node66 : Closed I LiteralKeys.keys11 state66 :=
  Indexed.check _ (.split 528391 .close .close .close) (by decide +kernel)
theorem node70 : Closed I LiteralKeys.keys11 state70 :=
  Indexed.check _ (.split 528391 .close .close (.split 2029567 (.split 4074991 (.split 2113567 .close .close .close) (.invalid false) .close) (.invalid false) .close)) (by decide +kernel)
theorem node84 : Closed I LiteralKeys.keys11 state84 :=
  Indexed.check _ .close (by decide +kernel)
theorem node85 : Closed I LiteralKeys.keys11 state85 :=
  Indexed.check _ (.split 2113567 .close (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) .close) (by decide +kernel)
theorem node96 : Closed I LiteralKeys.keys11 state96 :=
  Indexed.check _ (.split 2029567 (.split 2113567 .close .close (.split 2499967 .close (.split 4999933 (.split 16842751 .close .close .close) (.split 16842751 .close (.split 29212543 .close .close (.invalid true)) .close) (.invalid true)) (.invalid true))) (.invalid false) (.split 2113567 (.split 16777183 (.split 16842751 .close .close .close) (.invalid false) .close) (.split 2499967 .close .close (.invalid true)) .close)) (by decide +kernel)
theorem node130 : Closed I LiteralKeys.keys11 state130 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node131 : Closed I LiteralKeys.keys11 state131 :=
  Indexed.check _ .close (by decide +kernel)
theorem node132 : Closed I LiteralKeys.keys11 state132 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen11.Short2
