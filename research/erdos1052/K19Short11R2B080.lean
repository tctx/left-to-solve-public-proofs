import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node6076 : Closed I LiteralKeys.keys11 state6076 :=
  Indexed.check _ .close (by decide +kernel)
theorem node6077 : Closed I LiteralKeys.keys11 state6077 :=
  Indexed.check _ .close (by decide +kernel)
theorem node6079 : Closed I LiteralKeys.keys11 state6079 :=
  Indexed.check _ .close (by decide +kernel)
theorem node6080 : Closed I LiteralKeys.keys11 state6080 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node6082 : Closed I LiteralKeys.keys11 state6082 :=
  Indexed.check _ (.split 2029567 .close (.invalid false) .close) (by decide +kernel)
theorem node6086 : Closed I LiteralKeys.keys11 state6086 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node6088 : Closed I LiteralKeys.keys11 state6088 :=
  Indexed.check _ (.split 2096893 .close (.invalid false) (.split 2113567 .close .close (.split 2499967 .close (.split 4074991 (.split 4194271 .close (.invalid false) .close) (.invalid false) .close) (.invalid true)))) (by decide +kernel)
theorem node6104 : Closed I LiteralKeys.keys11 state6104 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
end K19Middle.Frozen11.Short2
