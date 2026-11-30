import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1721 : Closed I LiteralKeys.keys11 state1721 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1722 : Closed I LiteralKeys.keys11 state1722 :=
  Indexed.check _ (.split 1048573 .close (.invalid false) (.split 2029567 .close (.invalid false) (.split 2113567 .close .close .close))) (by decide +kernel)
theorem node1733 : Closed I LiteralKeys.keys11 state1733 :=
  Indexed.check _ (.split 528391 (.split 1048447 .close (.split 2029567 (.split 2113567 .close .close .close) (.invalid false) (.split 2113567 .close .close .close)) (.invalid true)) (.split 2029567 (.split 2113567 .close .close (.split 4074991 .close (.invalid false) .close)) (.invalid false) (.split 2113567 .close .close .close)) .close) (by decide +kernel)
theorem node1761 : Closed I LiteralKeys.keys11 state1761 :=
  Indexed.check _ (.split 528391 (.split 2029567 (.split 2113567 .close .close (.split 4074991 .close (.invalid false) .close)) (.invalid false) (.split 2113567 .close .close .close)) .close .close) (by decide +kernel)
theorem node1777 : Closed I LiteralKeys.keys11 state1777 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1778 : Closed I LiteralKeys.keys11 state1778 :=
  Indexed.check _ (.split 524287 (.split 528391 .close .close (.split 2029567 (.split 4074991 (.split 2113567 .close .close .close) (.invalid false) .close) (.invalid false) .close)) .close (.split 528391 (.split 1048573 (.split 2029567 (.split 4074991 (.split 2113567 .close .close .close) (.invalid false) .close) (.invalid false) .close) (.invalid false) .close) .close .close)) (by decide +kernel)
theorem node1811 : Closed I LiteralKeys.keys11 state1811 :=
  Indexed.check _ (.split 524287 (.split 528391 .close (.split 2029567 (.split 2113567 .close .close (.split 4074991 .close (.invalid false) .close)) (.invalid false) (.split 2113567 .close .close .close)) .close) (.split 528391 (.split 2029567 (.split 2113567 .close .close (.split 4074991 .close (.invalid false) .close)) (.invalid false) (.split 2113567 .close .close .close)) .close .close) .close) (by decide +kernel)
theorem node1845 : Closed I LiteralKeys.keys11 state1845 :=
  Indexed.check _ (.split 524287 (.split 528391 (.split 2029567 (.split 2113567 .close .close (.split 4074991 .close (.invalid false) .close)) (.invalid false) (.split 2113567 .close .close .close)) .close .close) .close .close) (by decide +kernel)
end K19Middle.Frozen11.Short2
