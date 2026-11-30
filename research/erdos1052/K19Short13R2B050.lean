import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node2048 : Closed I LiteralKeys.keys13 state2048 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2050 : Closed I LiteralKeys.keys13 state2050 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2052 : Closed I LiteralKeys.keys13 state2052 :=
  Indexed.check _ (.split 263167 .close .close (.split 524287 .close .close .close)) (by decide +kernel)
theorem node2059 : Closed I LiteralKeys.keys13 state2059 :=
  Indexed.check _ (.split 228223 (.split 2029567 .close (.invalid false) .close) .close (.invalid true)) (by decide +kernel)
theorem node2067 : Closed I LiteralKeys.keys13 state2067 :=
  Indexed.check _ (.split 263167 .close (.split 524287 .close (.split 528391 .close .close .close) .close) .close) (by decide +kernel)
theorem node2078 : Closed I LiteralKeys.keys13 state2078 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close .close .close) .close) (by decide +kernel)
theorem node2086 : Closed I LiteralKeys.keys13 state2086 :=
  Indexed.check _ (.split 528391 .close .close (.split 2029567 (.split 2113567 (.split 2499967 .close (.split 16842751 .close (.split 4194271 .close (.invalid false) (.split 4074991 .close (.invalid false) .close)) .close) (.invalid true)) (.split 2499967 .close .close (.invalid true)) .close) (.invalid false) .close)) (by decide +kernel)
theorem node2111 : Closed I LiteralKeys.keys13 state2111 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short2
