import K19Tagged13R5States
import K19TaggedNoHash
namespace K19Middle.Frozen13.Tagged5
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node369 : Closed I LiteralKeys.keys13 state369 :=
  TaggedList.closed 8 _ _ _ (.invalid true) (by decide +kernel)
theorem node370 : Closed I LiteralKeys.keys13 state370 :=
  TaggedList.closed 8 _ _ _ (.invalid true) (by decide +kernel)
theorem node371 : Closed I LiteralKeys.keys13 state371 :=
  TaggedList.closed 8 _ _ _ (.invalid false) (by decide +kernel)
theorem node372 : Closed I LiteralKeys.keys13 state372 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node373 : Closed I LiteralKeys.keys13 state373 :=
  TaggedList.closed 8 _ _ _ (.invalid true) (by decide +kernel)
theorem node374 : Closed I LiteralKeys.keys13 state374 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node375 : Closed I LiteralKeys.keys13 state375 :=
  TaggedList.closed 8 _ _ _ (.invalid true) (by decide +kernel)
theorem node376 : Closed I LiteralKeys.keys13 state376 :=
  TaggedList.closed 8 _ _ _ (.split 2029567 (.split 2113567 (.split 2499967 .close (.split 4074991 .close (.split 4194271 (.split 4999933 (.split 16842751 .close .close .close) .close (.invalid true)) (.invalid false) .close) (.invalid true)) (.invalid true)) (.split 2499967 (.split 4074991 .close .close (.invalid true)) .close (.invalid true)) .close) (.split 2113567 (.split 2499967 .close .close (.invalid true)) .close .close) (.invalid true)) (by decide +kernel)
end K19Middle.Frozen13.Tagged5
