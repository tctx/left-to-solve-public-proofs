import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1502 : Closed I LiteralKeys.keys13 state1502 :=
  Indexed.check _ (.split 2029567 (.split 2113567 (.split 16842751 .close .close .close) (.split 2499967 .close .close (.invalid true)) (.split 4074991 (.split 4194271 (.split 16842751 .close .close .close) (.invalid false) .close) (.invalid false) .close)) (.invalid false) (.split 2113567 (.split 4194271 (.split 16842751 .close .close .close) (.invalid false) .close) (.split 2499967 .close .close (.invalid true)) .close)) (by decide +kernel)
theorem node1536 : Closed I LiteralKeys.keys13 state1536 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1537 : Closed I LiteralKeys.keys13 state1537 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1538 : Closed I LiteralKeys.keys13 state1538 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1544 : Closed I LiteralKeys.keys13 state1544 :=
  Indexed.check _ (.split 4074991 .close (.invalid false) (.split 4194271 .close (.invalid false) (.split 16777183 (.split 16842751 .close .close .close) (.invalid false) .close))) (by decide +kernel)
theorem node1557 : Closed I LiteralKeys.keys13 state1557 :=
  Indexed.check _ (.split 2499967 .close .close (.invalid true)) (by decide +kernel)
theorem node1562 : Closed I LiteralKeys.keys13 state1562 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1566 : Closed I LiteralKeys.keys13 state1566 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short2
