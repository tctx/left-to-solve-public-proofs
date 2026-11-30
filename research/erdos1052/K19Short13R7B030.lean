import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1429 : Closed I LiteralKeys.keys13 state1429 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1432 : Closed I LiteralKeys.keys13 state1432 :=
  Indexed.check _ (.split 263167 .close .close (.split 524287 .close .close (.split 528391 .close .close (.split 1048573 (.split 2029567 .close (.invalid false) (.split 2113567 .close .close .close)) (.invalid false) .close)))) (by decide +kernel)
theorem node1451 : Closed I LiteralKeys.keys13 state1451 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1454 : Closed I LiteralKeys.keys13 state1454 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1455 : Closed I LiteralKeys.keys13 state1455 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1457 : Closed I LiteralKeys.keys13 state1457 :=
  Indexed.check _ (.split 2029567 .close (.invalid false) .close) (by decide +kernel)
theorem node1461 : Closed I LiteralKeys.keys13 state1461 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1465 : Closed I LiteralKeys.keys13 state1465 :=
  Indexed.check _ (.split 2499943 .close .close (.invalid true)) (by decide +kernel)
end K19Middle.Frozen13.Short7
