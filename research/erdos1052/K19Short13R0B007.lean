import K19Short13R0States
namespace K19Middle.Frozen13.Short0
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node200 : Closed I LiteralKeys.keys13 state200 :=
  Indexed.check _ .close (by decide +kernel)
theorem node201 : Closed I LiteralKeys.keys13 state201 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node202 : Closed I LiteralKeys.keys13 state202 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node203 : Closed I LiteralKeys.keys13 state203 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node204 : Closed I LiteralKeys.keys13 state204 :=
  Indexed.check _ (.split 16447 .close .close (.split 19531 (.split 32887 (.split 37657 (.split 131071 .close .close .close) .close (.invalid true)) .close (.invalid true)) .close (.invalid true))) (by decide +kernel)
theorem node220 : Closed I LiteralKeys.keys13 state220 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node221 : Closed I LiteralKeys.keys13 state221 :=
  Indexed.check _ .close (by decide +kernel)
theorem node222 : Closed I LiteralKeys.keys13 state222 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen13.Short0
