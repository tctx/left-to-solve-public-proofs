import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node4196 : Closed I LiteralKeys.keys11 state4196 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4197 : Closed I LiteralKeys.keys11 state4197 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4199 : Closed I LiteralKeys.keys11 state4199 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4200 : Closed I LiteralKeys.keys11 state4200 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node4202 : Closed I LiteralKeys.keys11 state4202 :=
  Indexed.check _ (.split 2029567 .close (.invalid false) .close) (by decide +kernel)
theorem node4206 : Closed I LiteralKeys.keys11 state4206 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node4208 : Closed I LiteralKeys.keys11 state4208 :=
  Indexed.check _ (.split 2096893 .close (.invalid false) (.split 2113567 .close .close (.split 2499967 .close (.split 4074991 (.split 4194271 .close (.invalid false) .close) (.invalid false) .close) (.invalid true)))) (by decide +kernel)
theorem node4224 : Closed I LiteralKeys.keys11 state4224 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
end K19Middle.Frozen11.Short2
