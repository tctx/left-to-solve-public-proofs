import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1591 : Closed I LiteralKeys.keys13 state1591 :=
  Indexed.check _ (.split 263167 (.split 524287 .close .close (.split 528391 .close .close .close)) .close (.split 524287 (.split 528391 .close .close .close) (.split 528391 .close .close .close) .close)) (by decide +kernel)
theorem node1610 : Closed I LiteralKeys.keys13 state1610 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1611 : Closed I LiteralKeys.keys13 state1611 :=
  Indexed.check _ (.split 263167 (.split 524287 (.split 528391 .close (.split 2113567 .close .close .close) .close) (.split 528391 (.split 2113567 .close .close .close) .close .close) .close) .close .close) (by decide +kernel)
theorem node1630 : Closed I LiteralKeys.keys13 state1630 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1631 : Closed I LiteralKeys.keys13 state1631 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1632 : Closed I LiteralKeys.keys13 state1632 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1633 : Closed I LiteralKeys.keys13 state1633 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1634 : Closed I LiteralKeys.keys13 state1634 :=
  Indexed.check _ (.split 8221 (.split 16447 (.split 32887 .close (.invalid false) .close) .close .close) (.invalid false) .close) (by decide +kernel)
end K19Middle.Frozen13.Short7
