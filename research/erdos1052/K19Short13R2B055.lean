import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node2321 : Closed I LiteralKeys.keys13 state2321 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2322 : Closed I LiteralKeys.keys13 state2322 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2323 : Closed I LiteralKeys.keys13 state2323 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2324 : Closed I LiteralKeys.keys13 state2324 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2325 : Closed I LiteralKeys.keys13 state2325 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2326 : Closed I LiteralKeys.keys13 state2326 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2327 : Closed I LiteralKeys.keys13 state2327 :=
  Indexed.check _ (.split 16381 (.split 16447 (.split 19531 (.split 131071 (.split 262111 .close .close (.invalid true)) (.split 263167 .close .close (.split 262111 .close (.split 263071 .close .close (.invalid true)) (.invalid true))) (.split 262111 .close .close (.invalid true))) .close (.invalid true)) .close .close) .close (.invalid true)) (by decide +kernel)
theorem node2355 : Closed I LiteralKeys.keys13 state2355 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen13.Short2
