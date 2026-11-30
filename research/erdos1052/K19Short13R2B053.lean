import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node2239 : Closed I LiteralKeys.keys13 state2239 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2240 : Closed I LiteralKeys.keys13 state2240 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2241 : Closed I LiteralKeys.keys13 state2241 :=
  Indexed.check _ (.split 263167 (.split 524287 .close .close (.split 528391 (.split 622477 .close .close (.invalid true)) .close .close)) .close .close) (by decide +kernel)
theorem node2254 : Closed I LiteralKeys.keys13 state2254 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2255 : Closed I LiteralKeys.keys13 state2255 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2262 : Closed I LiteralKeys.keys13 state2262 :=
  Indexed.check _ (.split 2113567 .close .close (.split 4998823 (.split 4074991 .close (.invalid false) (.split 4194271 .close (.invalid false) (.split 16842751 .close .close .close))) .close (.invalid true))) (by decide +kernel)
theorem node2278 : Closed I LiteralKeys.keys13 state2278 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node2279 : Closed I LiteralKeys.keys13 state2279 :=
  Indexed.check _ (.split 2113567 (.split 2509861 .close .close (.invalid true)) (.split 2509861 (.split 4194271 .close (.invalid false) (.split 4998823 (.split 17345023 .close .close (.invalid true)) (.split 16842751 (.split 29326783 (.split 33548287 .close .close (.invalid true)) .close (.invalid true)) .close .close) (.invalid true))) .close (.invalid true)) (.split 4194271 (.split 16842751 .close .close .close) (.invalid false) .close)) (by decide +kernel)
end K19Middle.Frozen13.Short2
