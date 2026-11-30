import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node602 : Closed I LiteralKeys.keys13 state602 :=
  Indexed.check _ .close (by decide +kernel)
theorem node603 : Closed I LiteralKeys.keys13 state603 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node604 : Closed I LiteralKeys.keys13 state604 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node605 : Closed I LiteralKeys.keys13 state605 :=
  Indexed.check _ .close (by decide +kernel)
theorem node606 : Closed I LiteralKeys.keys13 state606 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node607 : Closed I LiteralKeys.keys13 state607 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node608 : Closed I LiteralKeys.keys13 state608 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node609 : Closed I LiteralKeys.keys13 state609 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short2
