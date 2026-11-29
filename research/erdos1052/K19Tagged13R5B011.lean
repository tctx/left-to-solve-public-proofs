import K19Tagged13R5States
import K19TaggedNoHash
namespace K19Middle.Frozen13.Tagged5
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node490 : Closed I LiteralKeys.keys13 state490 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node491 : Closed I LiteralKeys.keys13 state491 :=
  TaggedList.closed 8 _ _ _ (.invalid true) (by decide +kernel)
theorem node492 : Closed I LiteralKeys.keys13 state492 :=
  TaggedList.closed 8 _ _ _ (.split 2029567 (.split 2113567 (.split 2499967 .close (.split 4074991 .close (.split 4194271 (.split 4999933 (.split 16842751 .close .close .close) .close (.invalid true)) (.invalid false) .close) (.invalid true)) (.invalid true)) (.split 2499967 (.split 4074991 .close .close (.invalid true)) .close (.invalid true)) .close) (.split 2113567 (.split 2499967 .close .close (.invalid true)) .close .close) (.invalid true)) (by decide +kernel)
theorem node526 : Closed I LiteralKeys.keys13 state526 :=
  TaggedList.closed 8 _ _ _ (.invalid true) (by decide +kernel)
theorem node527 : Closed I LiteralKeys.keys13 state527 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node528 : Closed I LiteralKeys.keys13 state528 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node529 : Closed I LiteralKeys.keys13 state529 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node530 : Closed I LiteralKeys.keys13 state530 :=
  TaggedList.closed 8 _ _ _ (.split 524287 (.split 528391 (.split 2029567 .close (.split 2113567 .close (.split 2499967 .close (.split 4194271 (.split 4999933 .close (.split 16842751 .close .close .close) (.invalid true)) (.invalid false) .close) (.invalid true)) .close) (.invalid true)) .close .close) .close .close) (by decide +kernel)
end K19Middle.Frozen13.Tagged5
