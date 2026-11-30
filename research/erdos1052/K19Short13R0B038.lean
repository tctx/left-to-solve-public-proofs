import K19Short13R0States
namespace K19Middle.Frozen13.Short0
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1477 : Closed I LiteralKeys.keys13 state1477 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1481 : Closed I LiteralKeys.keys13 state1481 :=
  Indexed.check _ (.split 524287 .close .close (.split 528391 .close .close (.split 1052287 .close (.split 2113567 .close .close .close) (.invalid true)))) (by decide +kernel)
theorem node1494 : Closed I LiteralKeys.keys13 state1494 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1495 : Closed I LiteralKeys.keys13 state1495 :=
  Indexed.check _ (.split 524287 (.split 528391 .close .close (.split 1052287 .close (.split 2113567 .close .close .close) (.invalid true))) .close (.split 528391 (.split 1052287 .close (.split 2113567 .close .close .close) (.invalid true)) .close .close)) (by decide +kernel)
theorem node1517 : Closed I LiteralKeys.keys13 state1517 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1518 : Closed I LiteralKeys.keys13 state1518 :=
  Indexed.check _ (.split 524287 (.split 528391 (.split 1052287 .close (.split 2113567 .close .close .close) (.invalid true)) .close .close) .close .close) (by decide +kernel)
theorem node1531 : Closed I LiteralKeys.keys13 state1531 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1532 : Closed I LiteralKeys.keys13 state1532 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen13.Short0
