import K19Tagged13R5States
import K19TaggedNoHash
namespace K19Middle.Frozen13.Tagged5
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node940 : Closed I LiteralKeys.keys13 state940 :=
  TaggedList.closed 8 _ _ _ (.split 524287 .close .close (.split 528391 .close .close .close)) (by decide +kernel)
theorem node947 : Closed I LiteralKeys.keys13 state947 :=
  TaggedList.closed 8 _ _ _ (.invalid false) (by decide +kernel)
theorem node949 : Closed I LiteralKeys.keys13 state949 :=
  TaggedList.closed 8 _ _ _ (.split 528391 .close .close .close) (by decide +kernel)
theorem node954 : Closed I LiteralKeys.keys13 state954 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node955 : Closed I LiteralKeys.keys13 state955 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node958 : Closed I LiteralKeys.keys13 state958 :=
  TaggedList.closed 8 _ _ _ (.split 2113567 .close .close (.split 2499967 .close (.split 4074991 .close (.split 4194271 .close (.invalid false) (.split 4999933 .close (.split 16777183 .close (.split 16842751 .close .close .close) (.invalid true)) (.invalid true))) (.invalid true)) (.invalid true))) (by decide +kernel)
theorem node980 : Closed I LiteralKeys.keys13 state980 :=
  TaggedList.closed 8 _ _ _ (.split 2113567 .close .close (.split 2499967 .close (.split 4194271 .close (.invalid false) (.split 4999933 (.split 16777183 (.split 16842751 .close .close .close) .close (.invalid true)) .close (.invalid true))) (.invalid true))) (by decide +kernel)
theorem node999 : Closed I LiteralKeys.keys13 state999 :=
  TaggedList.closed 8 _ _ _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen13.Tagged5
