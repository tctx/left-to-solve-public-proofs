import K19Short13R15States
namespace K19Middle.Frozen13.Short15
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node709 : Closed I LiteralKeys.keys13 state709 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node710 : Closed I LiteralKeys.keys13 state710 :=
  Indexed.check _ .close (by decide +kernel)
theorem node713 : Closed I LiteralKeys.keys13 state713 :=
  Indexed.check _ .close (by decide +kernel)
theorem node714 : Closed I LiteralKeys.keys13 state714 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node716 : Closed I LiteralKeys.keys13 state716 :=
  Indexed.check _ .close (by decide +kernel)
theorem node717 : Closed I LiteralKeys.keys13 state717 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node719 : Closed I LiteralKeys.keys13 state719 :=
  Indexed.check _ .close (by decide +kernel)
theorem node720 : Closed I LiteralKeys.keys13 state720 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short15
