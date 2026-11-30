import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1653 : Closed I LiteralKeys.keys11 state1653 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1657 : Closed I LiteralKeys.keys11 state1657 :=
  Indexed.check _ (.split 528391 .close .close .close) (by decide +kernel)
theorem node1661 : Closed I LiteralKeys.keys11 state1661 :=
  Indexed.check _ (.split 528391 .close (.split 2029567 (.split 2113567 .close .close (.split 4074991 .close (.invalid false) .close)) (.invalid false) (.split 2113567 .close .close .close)) (.split 2029567 .close (.invalid false) .close)) (by decide +kernel)
theorem node1681 : Closed I LiteralKeys.keys11 state1681 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1683 : Closed I LiteralKeys.keys11 state1683 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1685 : Closed I LiteralKeys.keys11 state1685 :=
  Indexed.check _ (.split 2029567 .close (.invalid false) .close) (by decide +kernel)
theorem node1689 : Closed I LiteralKeys.keys11 state1689 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1690 : Closed I LiteralKeys.keys11 state1690 :=
  Indexed.check _ (.split 2029567 (.split 2096893 (.split 2113567 (.split 4074991 .close (.invalid false) (.split 16842751 .close .close .close)) (.split 4074991 .close (.invalid false) (.split 16842751 .close .close .close)) .close) (.split 2113567 (.split 4074991 .close (.invalid false) (.split 16842751 .close .close .close)) .close .close) (.invalid true)) (.invalid false) .close) (by decide +kernel)
end K19Middle.Frozen11.Short2
