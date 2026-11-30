import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1369 : Closed I LiteralKeys.keys11 state1369 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1371 : Closed I LiteralKeys.keys11 state1371 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close .close .close) .close) (by decide +kernel)
theorem node1378 : Closed I LiteralKeys.keys11 state1378 :=
  Indexed.check _ (.split 524287 (.split 528391 .close .close .close) (.split 528391 .close .close (.split 2029567 (.split 4074991 (.split 2113567 .close .close .close) (.invalid false) .close) (.invalid false) .close)) (.split 528391 .close (.split 2113567 .close (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) .close) .close)) (by decide +kernel)
theorem node1409 : Closed I LiteralKeys.keys11 state1409 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1410 : Closed I LiteralKeys.keys11 state1410 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1411 : Closed I LiteralKeys.keys11 state1411 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1415 : Closed I LiteralKeys.keys11 state1415 :=
  Indexed.check _ (.split 524287 .close .close .close) (by decide +kernel)
theorem node1420 : Closed I LiteralKeys.keys11 state1420 :=
  Indexed.check _ (.split 528391 .close .close .close) (by decide +kernel)
end K19Middle.Frozen11.Short2
