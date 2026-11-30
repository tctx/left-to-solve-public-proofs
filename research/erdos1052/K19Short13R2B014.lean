import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node610 : Closed I LiteralKeys.keys13 state610 :=
  Indexed.check _ .close (by decide +kernel)
theorem node611 : Closed I LiteralKeys.keys13 state611 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node612 : Closed I LiteralKeys.keys13 state612 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node613 : Closed I LiteralKeys.keys13 state613 :=
  Indexed.check _ (.split 2113567 (.split 16842751 .close .close .close) .close .close) (by decide +kernel)
theorem node620 : Closed I LiteralKeys.keys13 state620 :=
  Indexed.check _ .close (by decide +kernel)
theorem node621 : Closed I LiteralKeys.keys13 state621 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node624 : Closed I LiteralKeys.keys13 state624 :=
  Indexed.check _ .close (by decide +kernel)
theorem node625 : Closed I LiteralKeys.keys13 state625 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short2
