import K19Tagged13R5States
import K19TaggedNoHash
namespace K19Middle.Frozen13.Tagged5
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node2 : Closed I LiteralKeys.keys13 state2 :=
  TaggedList.closed 8 _ _ _ (.split 8221 .close (.invalid false) (.split 16447 .close .close .close)) (by decide +kernel)
theorem node12 : Closed I LiteralKeys.keys13 state12 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node13 : Closed I LiteralKeys.keys13 state13 :=
  TaggedList.closed 8 _ _ _ (.split 19531 .close .close (.invalid true)) (by decide +kernel)
theorem node18 : Closed I LiteralKeys.keys13 state18 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node20 : Closed I LiteralKeys.keys13 state20 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node21 : Closed I LiteralKeys.keys13 state21 :=
  TaggedList.closed 8 _ _ _ (.invalid false) (by decide +kernel)
theorem node24 : Closed I LiteralKeys.keys13 state24 :=
  TaggedList.closed 8 _ _ _ (.split 262111 (.split 263167 .close .close .close) (.split 263167 .close .close (.split 524221 .close (.split 524287 .close .close .close) (.invalid true))) (.invalid true)) (by decide +kernel)
theorem node40 : Closed I LiteralKeys.keys13 state40 :=
  TaggedList.closed 8 _ _ _ (.invalid false) (by decide +kernel)
end K19Middle.Frozen13.Tagged5
