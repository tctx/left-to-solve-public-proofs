import K19Tagged13R5States
import K19TaggedNoHash
namespace K19Middle.Frozen13.Tagged5
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node226 : Closed I LiteralKeys.keys13 state226 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node228 : Closed I LiteralKeys.keys13 state228 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node230 : Closed I LiteralKeys.keys13 state230 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node232 : Closed I LiteralKeys.keys13 state232 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node234 : Closed I LiteralKeys.keys13 state234 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node236 : Closed I LiteralKeys.keys13 state236 :=
  TaggedList.closed 8 _ _ _ (.split 2096893 .close (.split 2113567 .close (.split 2499967 .close (.split 4074991 .close (.split 4194271 (.split 4999933 (.split 16842751 .close .close .close) .close (.invalid true)) (.invalid false) .close) (.invalid true)) (.invalid true)) .close) (.invalid true)) (by decide +kernel)
theorem node258 : Closed I LiteralKeys.keys13 state258 :=
  TaggedList.closed 8 _ _ _ (.split 2096893 (.split 2113567 .close (.split 2499967 .close .close (.invalid true)) .close) (.split 2113567 (.split 2499967 .close (.split 4194271 (.split 4999933 .close (.split 16842751 .close .close .close) (.invalid true)) (.invalid false) .close) (.invalid true)) (.split 2499967 .close .close (.invalid true)) .close) (.invalid true)) (by decide +kernel)
theorem node286 : Closed I LiteralKeys.keys13 state286 :=
  TaggedList.closed 8 _ _ _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen13.Tagged5
