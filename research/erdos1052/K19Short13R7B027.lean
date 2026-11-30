import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1318 : Closed I LiteralKeys.keys13 state1318 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1319 : Closed I LiteralKeys.keys13 state1319 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1320 : Closed I LiteralKeys.keys13 state1320 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1321 : Closed I LiteralKeys.keys13 state1321 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1324 : Closed I LiteralKeys.keys13 state1324 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1326 : Closed I LiteralKeys.keys13 state1326 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1327 : Closed I LiteralKeys.keys13 state1327 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1329 : Closed I LiteralKeys.keys13 state1329 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short7
