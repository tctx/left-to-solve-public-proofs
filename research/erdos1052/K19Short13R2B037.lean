import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1603 : Closed I LiteralKeys.keys13 state1603 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1605 : Closed I LiteralKeys.keys13 state1605 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1606 : Closed I LiteralKeys.keys13 state1606 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1608 : Closed I LiteralKeys.keys13 state1608 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1612 : Closed I LiteralKeys.keys13 state1612 :=
  Indexed.check _ (.split 68718952447 .close (.invalid false) .close) (by decide +kernel)
theorem node1616 : Closed I LiteralKeys.keys13 state1616 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1618 : Closed I LiteralKeys.keys13 state1618 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1620 : Closed I LiteralKeys.keys13 state1620 :=
  Indexed.check _ (.split 120089116813 .close (.split 137975824351 .close (.invalid false) (.split 139055800063 (.split 277027471327 .close (.invalid false) (.split 551903264767 (.split 558396211327 .close .close .close) .close (.invalid true))) (.invalid false) (.split 551903264767 (.split 277027471327 (.split 1103671787527 .close .close (.invalid true)) (.invalid false) (.split 1103671787527 .close .close (.invalid true))) .close (.invalid true)))) (.invalid true)) (by decide +kernel)
end K19Middle.Frozen13.Short2
