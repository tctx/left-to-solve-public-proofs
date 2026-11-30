import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1424 : Closed I LiteralKeys.keys11 state1424 :=
  Indexed.check _ (.split 528391 .close (.split 2029567 (.split 2113567 .close .close (.split 4074991 .close (.invalid false) .close)) (.invalid false) (.split 2113567 .close .close .close)) (.split 2029567 .close (.invalid false) .close)) (by decide +kernel)
theorem node1444 : Closed I LiteralKeys.keys11 state1444 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1445 : Closed I LiteralKeys.keys11 state1445 :=
  Indexed.check _ (.split 1048447 .close (.split 1048573 (.split 2029567 .close (.invalid false) .close) (.invalid false) (.split 2029567 (.split 2113567 (.split 2499967 .close .close (.invalid true)) (.split 4074991 .close (.invalid false) (.split 16842751 .close .close .close)) .close) (.invalid false) .close)) (.invalid true)) (by decide +kernel)
theorem node1470 : Closed I LiteralKeys.keys11 state1470 :=
  Indexed.check _ (.split 1048573 .close (.invalid false) (.split 2029567 .close (.invalid false) (.split 2113567 .close .close .close))) (by decide +kernel)
theorem node1480 : Closed I LiteralKeys.keys11 state1480 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close .close (.split 2029567 (.split 2113567 .close (.split 4074991 .close (.invalid false) .close) .close) (.invalid false) .close)) .close) (by decide +kernel)
theorem node1498 : Closed I LiteralKeys.keys11 state1498 :=
  Indexed.check _ (.split 524287 .close (.split 2029567 .close (.invalid false) .close) (.split 528391 .close .close .close)) (by decide +kernel)
theorem node1509 : Closed I LiteralKeys.keys11 state1509 :=
  Indexed.check _ (.split 528391 .close .close .close) (by decide +kernel)
theorem node1513 : Closed I LiteralKeys.keys11 state1513 :=
  Indexed.check _ (.split 528391 .close (.split 2029567 (.split 2113567 .close .close (.split 4074991 .close (.invalid false) .close)) (.invalid false) (.split 2113567 .close .close .close)) (.split 2029567 .close (.invalid false) .close)) (by decide +kernel)
end K19Middle.Frozen11.Short2
