import K19Short13R0States
namespace K19Middle.Frozen13.Short0
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1279 : Closed I LiteralKeys.keys13 state1279 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1280 : Closed I LiteralKeys.keys13 state1280 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1281 : Closed I LiteralKeys.keys13 state1281 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1282 : Closed I LiteralKeys.keys13 state1282 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1284 : Closed I LiteralKeys.keys13 state1284 :=
  Indexed.check _ (.split 19531 (.split 32887 .close .close (.invalid true)) (.split 32887 .close (.split 131071 .close .close (.split 228223 (.split 263167 .close .close (.split 524287 .close .close (.split 528391 .close .close .close))) .close (.invalid true))) (.invalid true)) (.invalid true)) (by decide +kernel)
theorem node1309 : Closed I LiteralKeys.keys13 state1309 :=
  Indexed.check _ (.split 19531 (.split 32887 (.split 37657 (.split 131071 .close .close .close) .close (.invalid true)) .close (.invalid true)) .close (.invalid true)) (by decide +kernel)
theorem node1322 : Closed I LiteralKeys.keys13 state1322 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1327 : Closed I LiteralKeys.keys13 state1327 :=
  Indexed.check _ (.split 131071 .close .close (.split 263071 .close .close (.invalid true))) (by decide +kernel)
end K19Middle.Frozen13.Short0
