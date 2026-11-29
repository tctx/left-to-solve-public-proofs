import K19Tagged13R5States
import K19TaggedNoHash
namespace K19Middle.Frozen13.Tagged5
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node555 : Closed I LiteralKeys.keys13 state555 :=
  TaggedList.closed 8 _ _ _ (.invalid true) (by decide +kernel)
theorem node556 : Closed I LiteralKeys.keys13 state556 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node557 : Closed I LiteralKeys.keys13 state557 :=
  TaggedList.closed 8 _ _ _ (.invalid true) (by decide +kernel)
theorem node558 : Closed I LiteralKeys.keys13 state558 :=
  TaggedList.closed 8 _ _ _ (.invalid false) (by decide +kernel)
theorem node559 : Closed I LiteralKeys.keys13 state559 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node560 : Closed I LiteralKeys.keys13 state560 :=
  TaggedList.closed 8 _ _ _ (.invalid true) (by decide +kernel)
theorem node562 : Closed I LiteralKeys.keys13 state562 :=
  TaggedList.closed 8 _ _ _ (.split 19531 .close .close (.invalid true)) (by decide +kernel)
theorem node566 : Closed I LiteralKeys.keys13 state566 :=
  TaggedList.closed 8 _ _ _ (.split 19531 (.split 32887 (.split 37657 .close .close (.invalid true)) (.invalid false) .close) .close (.invalid true)) (by decide +kernel)
end K19Middle.Frozen13.Tagged5
