import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node2903 : Closed I LiteralKeys.keys11 state2903 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2904 : Closed I LiteralKeys.keys11 state2904 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2905 : Closed I LiteralKeys.keys11 state2905 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2906 : Closed I LiteralKeys.keys11 state2906 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2909 : Closed I LiteralKeys.keys11 state2909 :=
  Indexed.check _ (.split 131071 .close .close (.split 156217 .close .close (.invalid true))) (by decide +kernel)
theorem node2919 : Closed I LiteralKeys.keys11 state2919 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close (.split 622477 .close .close (.invalid true)) (.split 2029567 .close (.invalid false) .close)) (.split 528391 .close .close (.split 622477 .close .close (.invalid true)))) (by decide +kernel)
theorem node2939 : Closed I LiteralKeys.keys11 state2939 :=
  Indexed.check _ (.split 528391 .close (.split 622477 .close (.split 1244953 .close (.split 2113567 .close .close (.split 2029567 .close (.invalid false) .close)) (.invalid true)) (.invalid true)) (.split 2029567 .close (.invalid false) .close)) (by decide +kernel)
theorem node2958 : Closed I LiteralKeys.keys11 state2958 :=
  Indexed.check _ (.split 528391 (.split 2029567 (.split 2113567 .close .close (.split 4074991 .close (.invalid false) .close)) (.invalid false) (.split 2113567 .close .close .close)) (.split 2029567 (.split 2113567 .close .close (.split 4074991 .close (.invalid false) .close)) (.invalid false) (.split 2113567 .close .close .close)) (.split 2029567 .close (.invalid false) .close)) (by decide +kernel)
end K19Middle.Frozen11.Short2
