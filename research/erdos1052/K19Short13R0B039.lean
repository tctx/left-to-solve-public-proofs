import K19Short13R0States
namespace K19Middle.Frozen13.Short0
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1533 : Closed I LiteralKeys.keys13 state1533 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1534 : Closed I LiteralKeys.keys13 state1534 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1539 : Closed I LiteralKeys.keys13 state1539 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close (.split 1048447 (.split 1048573 (.split 1052287 .close .close (.invalid true)) (.split 1052287 (.split 2113567 .close (.split 4209151 .close (.split 16842751 (.split 29326783 (.split 33673207 .close .close (.invalid true)) .close (.invalid true)) .close .close) (.invalid true)) .close) .close (.invalid true)) (.invalid true)) (.invalid false) .close) .close) .close) (by decide +kernel)
theorem node1573 : Closed I LiteralKeys.keys13 state1573 :=
  Indexed.check _ (.split 524287 (.split 528391 (.split 1052287 .close .close (.invalid true)) .close .close) .close .close) (by decide +kernel)
theorem node1583 : Closed I LiteralKeys.keys13 state1583 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1584 : Closed I LiteralKeys.keys13 state1584 :=
  Indexed.check _ (.split 263167 (.split 524287 (.split 528391 .close .close .close) .close .close) .close .close) (by decide +kernel)
theorem node1594 : Closed I LiteralKeys.keys13 state1594 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1595 : Closed I LiteralKeys.keys13 state1595 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
end K19Middle.Frozen13.Short0
