import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1211 : Closed I LiteralKeys.keys13 state1211 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1212 : Closed I LiteralKeys.keys13 state1212 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1213 : Closed I LiteralKeys.keys13 state1213 :=
  Indexed.check _ (.split 524287 (.split 528391 (.split 2113567 .close (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) .close) .close .close) .close .close) (by decide +kernel)
theorem node1229 : Closed I LiteralKeys.keys13 state1229 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1230 : Closed I LiteralKeys.keys13 state1230 :=
  Indexed.check _ (.split 524221 (.split 524287 (.split 528391 .close .close .close) .close (.split 528391 .close .close .close)) .close (.invalid true)) (by decide +kernel)
theorem node1243 : Closed I LiteralKeys.keys13 state1243 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1247 : Closed I LiteralKeys.keys13 state1247 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1249 : Closed I LiteralKeys.keys13 state1249 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short2
