import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1704 : Closed I LiteralKeys.keys13 state1704 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1706 : Closed I LiteralKeys.keys13 state1706 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1707 : Closed I LiteralKeys.keys13 state1707 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1709 : Closed I LiteralKeys.keys13 state1709 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1712 : Closed I LiteralKeys.keys13 state1712 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1716 : Closed I LiteralKeys.keys13 state1716 :=
  Indexed.check _ (.split 120089116813 .close (.split 137975824351 .close (.invalid false) (.split 139055800063 (.split 277027471327 .close (.invalid false) .close) (.invalid false) (.split 551903264767 (.split 277027471327 (.split 558396211327 .close .close .close) (.invalid false) (.split 1103671787527 .close .close (.invalid true))) .close (.invalid true)))) (.invalid true)) (by decide +kernel)
theorem node1741 : Closed I LiteralKeys.keys13 state1741 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1742 : Closed I LiteralKeys.keys13 state1742 :=
  Indexed.check _ (.split 120089116813 .close (.split 551903264767 (.split 554059169407 .close (.split 1103671787527 .close .close (.invalid true)) (.invalid true)) .close (.invalid true)) (.invalid true)) (by decide +kernel)
end K19Middle.Frozen13.Short2
