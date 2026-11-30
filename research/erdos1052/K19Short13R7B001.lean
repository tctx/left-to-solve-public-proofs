import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node56 : Closed I LiteralKeys.keys13 state56 :=
  Indexed.check _ .close (by decide +kernel)
theorem node60 : Closed I LiteralKeys.keys13 state60 :=
  Indexed.check _ (.split 524287 .close .close .close) (by decide +kernel)
theorem node65 : Closed I LiteralKeys.keys13 state65 :=
  Indexed.check _ .close (by decide +kernel)
theorem node66 : Closed I LiteralKeys.keys13 state66 :=
  Indexed.check _ .close (by decide +kernel)
theorem node68 : Closed I LiteralKeys.keys13 state68 :=
  Indexed.check _ .close (by decide +kernel)
theorem node69 : Closed I LiteralKeys.keys13 state69 :=
  Indexed.check _ .close (by decide +kernel)
theorem node71 : Closed I LiteralKeys.keys13 state71 :=
  Indexed.check _ .close (by decide +kernel)
theorem node73 : Closed I LiteralKeys.keys13 state73 :=
  Indexed.check _ (.split 2029567 .close (.invalid false) .close) (by decide +kernel)
end K19Middle.Frozen13.Short7
