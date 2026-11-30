import K19Short13R0States
namespace K19Middle.Frozen13.Short0
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1259 : Closed I LiteralKeys.keys13 state1259 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1260 : Closed I LiteralKeys.keys13 state1260 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1261 : Closed I LiteralKeys.keys13 state1261 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1262 : Closed I LiteralKeys.keys13 state1262 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1263 : Closed I LiteralKeys.keys13 state1263 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1264 : Closed I LiteralKeys.keys13 state1264 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1265 : Closed I LiteralKeys.keys13 state1265 :=
  Indexed.check _ (.split 524221 (.split 524287 (.split 528391 .close .close .close) (.split 528391 .close .close .close) .close) (.invalid false) .close) (by decide +kernel)
theorem node1278 : Closed I LiteralKeys.keys13 state1278 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short0
