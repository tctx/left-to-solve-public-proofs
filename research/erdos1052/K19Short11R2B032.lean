import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node2585 : Closed I LiteralKeys.keys11 state2585 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close .close (.split 622477 .close .close (.invalid true))) (.split 528391 .close .close .close)) (by decide +kernel)
theorem node2599 : Closed I LiteralKeys.keys11 state2599 :=
  Indexed.check _ (.split 528391 .close .close (.split 622477 .close .close (.invalid true))) (by decide +kernel)
theorem node2606 : Closed I LiteralKeys.keys11 state2606 :=
  Indexed.check _ (.split 528391 .close .close (.split 622477 (.split 2029567 (.split 4074991 (.split 2113567 .close .close .close) (.invalid false) .close) (.invalid false) .close) .close (.invalid true))) (by decide +kernel)
theorem node2623 : Closed I LiteralKeys.keys11 state2623 :=
  Indexed.check _ (.split 622477 .close .close (.invalid true)) (by decide +kernel)
theorem node2627 : Closed I LiteralKeys.keys11 state2627 :=
  Indexed.check _ (.split 622477 (.split 2499943 (.split 2509861 .close .close (.invalid true)) .close (.invalid true)) .close (.invalid true)) (by decide +kernel)
theorem node2637 : Closed I LiteralKeys.keys11 state2637 :=
  Indexed.check _ (.split 622477 (.split 1048573 (.split 2029567 (.split 2113567 .close .close (.split 2499943 (.split 2509861 .close .close (.invalid true)) .close (.invalid true))) (.invalid false) (.split 2113567 (.split 2499943 .close .close (.invalid true)) (.split 16777183 (.split 16842751 .close .close .close) (.invalid false) .close) .close)) (.invalid false) .close) .close (.invalid true)) (by decide +kernel)
theorem node2669 : Closed I LiteralKeys.keys11 state2669 :=
  Indexed.check _ (.split 528391 .close (.split 622477 .close (.split 1244953 .close (.split 2113567 .close .close .close) (.invalid true)) (.invalid true)) .close) (by decide +kernel)
theorem node2683 : Closed I LiteralKeys.keys11 state2683 :=
  Indexed.check _ (.split 622477 (.split 2499943 .close .close (.invalid true)) (.split 1048573 (.split 1244953 .close (.split 2113567 .close .close .close) (.invalid true)) (.split 1244953 (.split 2113567 (.split 2029567 .close (.invalid false) .close) .close (.split 29326783 (.split 16842751 .close .close .close) .close (.invalid true))) .close (.invalid true)) (.invalid true)) (.invalid true)) (by decide +kernel)
end K19Middle.Frozen11.Short2
