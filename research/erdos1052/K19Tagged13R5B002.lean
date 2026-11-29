import K19Tagged13R5States
import K19TaggedNoHash
namespace K19Middle.Frozen13.Tagged5
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node121 : Closed I LiteralKeys.keys13 state121 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node123 : Closed I LiteralKeys.keys13 state123 :=
  TaggedList.closed 8 _ _ _ (.split 1048447 .close (.split 1048573 .close (.invalid false) (.split 2029567 .close .close (.invalid true))) (.invalid true)) (by decide +kernel)
theorem node134 : Closed I LiteralKeys.keys13 state134 :=
  TaggedList.closed 8 _ _ _ (.split 1048573 .close (.invalid false) (.split 2029567 (.split 2113567 .close .close .close) (.split 2113567 .close .close .close) (.invalid true))) (by decide +kernel)
theorem node148 : Closed I LiteralKeys.keys13 state148 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node149 : Closed I LiteralKeys.keys13 state149 :=
  TaggedList.closed 8 _ _ _ (.invalid false) (by decide +kernel)
theorem node152 : Closed I LiteralKeys.keys13 state152 :=
  TaggedList.closed 8 _ _ _ (.split 2113567 .close .close (.split 2499967 .close (.split 4074991 (.split 4194271 (.split 4999933 .close (.split 16842751 .close (.split 29212543 .close (.invalid false) .close) .close) (.invalid true)) (.split 4999933 (.split 16842751 .close .close .close) .close (.invalid true)) (.invalid true)) (.split 4194271 (.split 4999933 (.split 16842751 .close .close .close) .close (.invalid true)) .close (.invalid true)) (.invalid true)) (.invalid true))) (by decide +kernel)
theorem node189 : Closed I LiteralKeys.keys13 state189 :=
  TaggedList.closed 8 _ _ _ (.split 2113567 .close .close (.split 2499967 (.split 4074991 (.split 4194271 .close .close (.invalid true)) .close (.invalid true)) .close (.invalid true))) (by decide +kernel)
theorem node202 : Closed I LiteralKeys.keys13 state202 :=
  TaggedList.closed 8 _ _ _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen13.Tagged5
