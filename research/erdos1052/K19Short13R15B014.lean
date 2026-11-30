import K19Short13R15States
namespace K19Middle.Frozen13.Short15
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1308 : Closed I LiteralKeys.keys13 state1308 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1309 : Closed I LiteralKeys.keys13 state1309 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1310 : Closed I LiteralKeys.keys13 state1310 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1311 : Closed I LiteralKeys.keys13 state1311 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1312 : Closed I LiteralKeys.keys13 state1312 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1313 : Closed I LiteralKeys.keys13 state1313 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1314 : Closed I LiteralKeys.keys13 state1314 :=
  Indexed.check _ (.split 8191 .close (.split 8221 (.split 16381 (.split 16447 (.split 19531 (.split 32887 (.split 131071 .close .close (.split 262111 .close (.split 263167 .close (.split 524287 .close .close .close) .close) (.invalid true))) (.invalid false) .close) (.invalid false) .close) .close .close) .close (.invalid true)) (.invalid false) .close) .close) (by decide +kernel)
end K19Middle.Frozen13.Short15
