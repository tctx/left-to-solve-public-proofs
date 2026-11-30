import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1211 : Closed I LiteralKeys.keys13 state1211 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1213 : Closed I LiteralKeys.keys13 state1213 :=
  Indexed.check _ (.split 2113567 .close .close (.split 2499967 .close (.split 4074991 (.split 4194271 (.split 16842751 .close .close .close) .close (.invalid true)) (.invalid false) .close) (.invalid true))) (by decide +kernel)
theorem node1229 : Closed I LiteralKeys.keys13 state1229 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1230 : Closed I LiteralKeys.keys13 state1230 :=
  Indexed.check _ (.split 2113567 (.split 2499967 .close (.split 4194271 (.split 16842751 .close .close .close) .close (.invalid true)) (.invalid true)) (.split 2499967 (.split 4194271 .close .close (.invalid true)) .close (.invalid true)) .close) (by decide +kernel)
theorem node1249 : Closed I LiteralKeys.keys13 state1249 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1253 : Closed I LiteralKeys.keys13 state1253 :=
  Indexed.check _ (.split 2113567 .close .close (.split 2499967 .close (.split 4074991 (.split 4194271 (.split 4999933 .close (.split 16777183 (.split 16842751 .close .close (.split 67108351 .close .close (.invalid true))) .close (.invalid true)) (.invalid true)) .close (.invalid true)) (.invalid false) .close) (.invalid true))) (by decide +kernel)
theorem node1278 : Closed I LiteralKeys.keys13 state1278 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1279 : Closed I LiteralKeys.keys13 state1279 :=
  Indexed.check _ (.split 2113567 (.split 2499967 .close (.split 4194271 (.split 4999933 .close (.split 16777183 (.split 16842751 .close .close (.split 67108351 .close .close (.invalid true))) .close (.invalid true)) (.invalid true)) .close (.invalid true)) (.invalid true)) (.split 2499967 (.split 4194271 (.split 16842751 .close .close .close) .close (.invalid true)) .close (.invalid true)) .close) (by decide +kernel)
end K19Middle.Frozen13.Short7
