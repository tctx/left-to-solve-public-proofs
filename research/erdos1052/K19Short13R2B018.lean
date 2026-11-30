import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node747 : Closed I LiteralKeys.keys13 state747 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node748 : Closed I LiteralKeys.keys13 state748 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node749 : Closed I LiteralKeys.keys13 state749 :=
  Indexed.check _ .close (by decide +kernel)
theorem node750 : Closed I LiteralKeys.keys13 state750 :=
  Indexed.check _ .close (by decide +kernel)
theorem node751 : Closed I LiteralKeys.keys13 state751 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node752 : Closed I LiteralKeys.keys13 state752 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node753 : Closed I LiteralKeys.keys13 state753 :=
  Indexed.check _ (.split 2113567 (.split 16842751 .close .close .close) .close .close) (by decide +kernel)
theorem node760 : Closed I LiteralKeys.keys13 state760 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short2
