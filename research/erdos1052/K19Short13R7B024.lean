import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1199 : Closed I LiteralKeys.keys13 state1199 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1200 : Closed I LiteralKeys.keys13 state1200 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1201 : Closed I LiteralKeys.keys13 state1201 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1202 : Closed I LiteralKeys.keys13 state1202 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1203 : Closed I LiteralKeys.keys13 state1203 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1204 : Closed I LiteralKeys.keys13 state1204 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1205 : Closed I LiteralKeys.keys13 state1205 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1206 : Closed I LiteralKeys.keys13 state1206 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
end K19Middle.Frozen13.Short7
