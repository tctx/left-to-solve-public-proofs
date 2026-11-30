import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1755 : Closed I LiteralKeys.keys13 state1755 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1756 : Closed I LiteralKeys.keys13 state1756 :=
  Indexed.check _ (.split 120089116813 .close (.split 551903264767 (.split 554059169407 .close (.split 1103671787527 .close .close (.invalid true)) (.invalid true)) .close (.invalid true)) (.invalid true)) (by decide +kernel)
theorem node1769 : Closed I LiteralKeys.keys13 state1769 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1773 : Closed I LiteralKeys.keys13 state1773 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1775 : Closed I LiteralKeys.keys13 state1775 :=
  Indexed.check _ (.split 551903264767 (.split 277027471327 (.split 1103671787527 .close .close (.invalid true)) (.invalid false) (.split 1103671787527 .close .close (.invalid true))) .close (.invalid true)) (by decide +kernel)
theorem node1788 : Closed I LiteralKeys.keys13 state1788 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1789 : Closed I LiteralKeys.keys13 state1789 :=
  Indexed.check _ (.split 139055800063 (.split 551903264767 (.split 277027471327 (.split 1103671787527 .close .close (.invalid true)) (.invalid false) (.split 1103671787527 .close .close (.invalid true))) .close (.invalid true)) (.invalid false) (.split 551903264767 (.split 277027471327 (.split 1103671787527 .close .close (.invalid true)) (.invalid false) (.split 1103671787527 .close .close (.invalid true))) .close (.invalid true))) (by decide +kernel)
theorem node1817 : Closed I LiteralKeys.keys13 state1817 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen13.Short2
