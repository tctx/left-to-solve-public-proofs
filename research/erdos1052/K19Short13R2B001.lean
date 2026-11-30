import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node84 : Closed I LiteralKeys.keys13 state84 :=
  Indexed.check _ .close (by decide +kernel)
theorem node86 : Closed I LiteralKeys.keys13 state86 :=
  Indexed.check _ .close (by decide +kernel)
theorem node87 : Closed I LiteralKeys.keys13 state87 :=
  Indexed.check _ .close (by decide +kernel)
theorem node88 : Closed I LiteralKeys.keys13 state88 :=
  Indexed.check _ (.split 1048573 .close (.split 2029567 (.split 2113567 (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) (.split 2499967 (.split 4074991 (.split 4194271 .close (.invalid false) (.split 16842751 .close .close .close)) (.invalid false) (.split 4194271 (.split 16842751 .close .close .close) (.invalid false) .close)) .close (.invalid true)) .close) (.invalid false) .close) (.invalid true)) (by decide +kernel)
theorem node122 : Closed I LiteralKeys.keys13 state122 :=
  Indexed.check _ .close (by decide +kernel)
theorem node123 : Closed I LiteralKeys.keys13 state123 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node124 : Closed I LiteralKeys.keys13 state124 :=
  Indexed.check _ (.split 524221 (.split 524287 (.split 528391 .close .close .close) .close (.split 528391 .close .close .close)) .close (.invalid true)) (by decide +kernel)
theorem node137 : Closed I LiteralKeys.keys13 state137 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short2
