import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node2284 : Closed I LiteralKeys.keys11 state2284 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2285 : Closed I LiteralKeys.keys11 state2285 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2288 : Closed I LiteralKeys.keys11 state2288 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2290 : Closed I LiteralKeys.keys11 state2290 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2292 : Closed I LiteralKeys.keys11 state2292 :=
  Indexed.check _ (.split 263167 .close (.split 524287 .close .close .close) (.split 524287 .close .close .close)) (by decide +kernel)
theorem node2303 : Closed I LiteralKeys.keys11 state2303 :=
  Indexed.check _ (.split 263167 .close (.split 524287 .close (.split 528391 .close .close .close) (.split 528391 .close .close .close)) (.split 524287 .close .close (.split 528391 .close .close (.split 2113567 .close .close .close)))) (by decide +kernel)
theorem node2326 : Closed I LiteralKeys.keys11 state2326 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close .close .close) (.split 528391 .close .close .close)) (by decide +kernel)
theorem node2336 : Closed I LiteralKeys.keys11 state2336 :=
  Indexed.check _ (.split 524287 (.split 528391 .close .close (.split 2029567 (.split 4074991 (.split 2113567 .close .close .close) (.invalid false) .close) (.invalid false) .close)) .close (.split 528391 (.split 1048573 (.split 2029567 (.split 4074991 (.split 2113567 .close .close .close) (.invalid false) .close) (.invalid false) .close) (.invalid false) .close) .close .close)) (by decide +kernel)
end K19Middle.Frozen11.Short2
