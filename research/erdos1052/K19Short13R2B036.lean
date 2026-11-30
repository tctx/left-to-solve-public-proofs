import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1568 : Closed I LiteralKeys.keys13 state1568 :=
  Indexed.check _ (.split 16842751 .close .close .close) (by decide +kernel)
theorem node1572 : Closed I LiteralKeys.keys13 state1572 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1574 : Closed I LiteralKeys.keys13 state1574 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1582 : Closed I LiteralKeys.keys13 state1582 :=
  Indexed.check _ (.split 2147483647 .close .close .close) (by decide +kernel)
theorem node1586 : Closed I LiteralKeys.keys13 state1586 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1588 : Closed I LiteralKeys.keys13 state1588 :=
  Indexed.check _ (.split 2147483647 .close (.split 2086395901 .close (.invalid false) (.split 2164293631 .close .close .close)) .close) (by decide +kernel)
theorem node1598 : Closed I LiteralKeys.keys13 state1598 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1601 : Closed I LiteralKeys.keys13 state1601 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short2
