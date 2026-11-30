import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1573 : Closed I LiteralKeys.keys13 state1573 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1574 : Closed I LiteralKeys.keys13 state1574 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1578 : Closed I LiteralKeys.keys13 state1578 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1579 : Closed I LiteralKeys.keys13 state1579 :=
  Indexed.check _ (.split 32887 .close (.invalid false) .close) (by decide +kernel)
theorem node1584 : Closed I LiteralKeys.keys13 state1584 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1586 : Closed I LiteralKeys.keys13 state1586 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1587 : Closed I LiteralKeys.keys13 state1587 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1589 : Closed I LiteralKeys.keys13 state1589 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short7
