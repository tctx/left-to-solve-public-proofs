import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1532 : Closed I LiteralKeys.keys11 state1532 :=
  Indexed.check _ (.split 528391 .close (.split 1048573 (.split 2029567 .close (.invalid false) .close) (.invalid false) (.split 2029567 (.split 2113567 (.split 4074991 .close (.invalid false) (.split 16842751 .close .close .close)) (.split 4074991 .close (.invalid false) (.split 16842751 .close .close .close)) .close) (.invalid false) .close)) .close) (by decide +kernel)
theorem node1560 : Closed I LiteralKeys.keys11 state1560 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1563 : Closed I LiteralKeys.keys11 state1563 :=
  Indexed.check _ (.split 528391 .close (.split 2029567 (.split 2113567 .close .close .close) (.invalid false) (.split 2113567 .close .close .close)) (.split 2029567 .close (.invalid false) .close)) (by decide +kernel)
theorem node1579 : Closed I LiteralKeys.keys11 state1579 :=
  Indexed.check _ (.split 528391 (.split 2029567 (.split 2113567 .close .close (.split 4074991 .close (.invalid false) .close)) (.invalid false) (.split 2113567 .close .close .close)) .close .close) (by decide +kernel)
theorem node1595 : Closed I LiteralKeys.keys11 state1595 :=
  Indexed.check _ (.split 528391 (.split 1048573 (.split 2029567 .close (.invalid false) .close) (.invalid false) (.split 2029567 (.split 2113567 (.split 4074991 .close (.invalid false) (.split 16842751 .close .close .close)) (.split 4074991 .close (.invalid false) (.split 16842751 .close .close .close)) .close) (.invalid false) .close)) .close .close) (by decide +kernel)
theorem node1623 : Closed I LiteralKeys.keys11 state1623 :=
  Indexed.check _ (.split 524287 (.split 528391 (.split 2029567 (.split 2113567 .close .close .close) (.invalid false) (.split 2113567 .close .close .close)) .close .close) .close .close) (by decide +kernel)
theorem node1639 : Closed I LiteralKeys.keys11 state1639 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1640 : Closed I LiteralKeys.keys11 state1640 :=
  Indexed.check _ (.split 524221 (.split 524287 (.split 528391 .close .close .close) .close (.split 528391 .close .close .close)) .close (.invalid true)) (by decide +kernel)
end K19Middle.Frozen11.Short2
