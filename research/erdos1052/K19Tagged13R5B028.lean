import K19Tagged13R5States
import K19TaggedNoHash
namespace K19Middle.Frozen13.Tagged5
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1387 : Closed I LiteralKeys.keys13 state1387 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node1388 : Closed I LiteralKeys.keys13 state1388 :=
  TaggedList.closed 8 _ _ _ (.invalid true) (by decide +kernel)
theorem node1389 : Closed I LiteralKeys.keys13 state1389 :=
  TaggedList.closed 8 _ _ _ (.invalid true) (by decide +kernel)
theorem node1390 : Closed I LiteralKeys.keys13 state1390 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node1391 : Closed I LiteralKeys.keys13 state1391 :=
  TaggedList.closed 8 _ _ _ (.split 2113567 (.split 2499967 .close (.split 4194271 .close (.invalid false) (.split 4999933 (.split 16842751 .close .close .close) .close (.invalid true))) (.invalid true)) .close .close) (by decide +kernel)
theorem node1407 : Closed I LiteralKeys.keys13 state1407 :=
  TaggedList.closed 8 _ _ _ (.invalid true) (by decide +kernel)
theorem node1408 : Closed I LiteralKeys.keys13 state1408 :=
  TaggedList.closed 8 _ _ _ (.invalid false) (by decide +kernel)
theorem node1409 : Closed I LiteralKeys.keys13 state1409 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
end K19Middle.Frozen13.Tagged5
