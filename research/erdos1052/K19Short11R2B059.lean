import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node4590 : Closed I LiteralKeys.keys11 state4590 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node4591 : Closed I LiteralKeys.keys11 state4591 :=
  Indexed.check _ (.split 2096893 (.split 2113567 .close .close .close) (.invalid false) (.split 2113567 .close (.split 4194271 .close (.invalid false) (.split 16842751 .close .close .close)) (.split 4194271 (.split 16842751 .close .close .close) (.invalid false) .close))) (by decide +kernel)
theorem node4613 : Closed I LiteralKeys.keys11 state4613 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4614 : Closed I LiteralKeys.keys11 state4614 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node4616 : Closed I LiteralKeys.keys11 state4616 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4618 : Closed I LiteralKeys.keys11 state4618 :=
  Indexed.check _ (.split 2029567 .close (.invalid false) (.split 2113567 .close .close .close)) (by decide +kernel)
theorem node4625 : Closed I LiteralKeys.keys11 state4625 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node4628 : Closed I LiteralKeys.keys11 state4628 :=
  Indexed.check _ (.split 2096893 .close (.invalid false) (.split 2113567 .close .close (.split 4074991 .close (.invalid false) (.split 4194271 .close (.invalid false) (.split 16777183 (.split 16842751 .close .close .close) (.invalid false) .close))))) (by decide +kernel)
end K19Middle.Frozen11.Short2
