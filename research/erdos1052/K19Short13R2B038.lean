import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1651 : Closed I LiteralKeys.keys13 state1651 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1652 : Closed I LiteralKeys.keys13 state1652 :=
  Indexed.check _ (.split 120089116813 .close (.split 551903264767 (.split 554059169407 .close (.split 1103671787527 .close .close (.invalid true)) (.invalid true)) .close (.invalid true)) (.invalid true)) (by decide +kernel)
theorem node1665 : Closed I LiteralKeys.keys13 state1665 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1666 : Closed I LiteralKeys.keys13 state1666 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1667 : Closed I LiteralKeys.keys13 state1667 :=
  Indexed.check _ (.split 33382334431 (.split 60044558407 .close (.split 120089116813 .close (.split 551903264767 (.split 554059169407 .close (.split 558396211327 .close (.split 1103671787527 .close .close (.invalid true)) .close) (.invalid true)) .close (.invalid true)) (.invalid true)) (.invalid true)) (.invalid false) .close) (by decide +kernel)
theorem node1689 : Closed I LiteralKeys.keys13 state1689 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1690 : Closed I LiteralKeys.keys13 state1690 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1691 : Closed I LiteralKeys.keys13 state1691 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen13.Short2
