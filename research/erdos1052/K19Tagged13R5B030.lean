import K19Tagged13R5States
import K19TaggedNoHash
namespace K19Middle.Frozen13.Tagged5
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1479 : Closed I LiteralKeys.keys13 state1479 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node1480 : Closed I LiteralKeys.keys13 state1480 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node1481 : Closed I LiteralKeys.keys13 state1481 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node1482 : Closed I LiteralKeys.keys13 state1482 :=
  TaggedList.closed 8 _ _ _ (.invalid false) (by decide +kernel)
theorem node1487 : Closed I LiteralKeys.keys13 state1487 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node1489 : Closed I LiteralKeys.keys13 state1489 :=
  TaggedList.closed 8 _ _ _ (.split 2113567 (.split 2499967 .close .close (.invalid true)) (.split 2499967 .close (.split 4074991 (.split 4194271 .close (.invalid false) (.split 4999933 (.split 16842751 .close (.split 29212543 (.split 33554167 .close (.invalid false) .close) (.invalid false) .close) .close) .close (.invalid true))) .close (.invalid true)) (.invalid true)) .close) (by decide +kernel)
theorem node1517 : Closed I LiteralKeys.keys13 state1517 :=
  TaggedList.closed 8 _ _ _ (.split 2113567 (.split 2499967 .close (.split 4194271 .close (.invalid false) (.split 4999933 (.split 16842751 .close .close .close) .close (.invalid true))) (.invalid true)) .close .close) (by decide +kernel)
theorem node1533 : Closed I LiteralKeys.keys13 state1533 :=
  TaggedList.closed 8 _ _ _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen13.Tagged5
