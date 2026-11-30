import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1291 : Closed I LiteralKeys.keys11 state1291 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1293 : Closed I LiteralKeys.keys11 state1293 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1295 : Closed I LiteralKeys.keys11 state1295 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1298 : Closed I LiteralKeys.keys11 state1298 :=
  Indexed.check _ (.split 262111 .close (.split 263167 .close (.split 524287 .close .close .close) .close) (.invalid true)) (by decide +kernel)
theorem node1309 : Closed I LiteralKeys.keys11 state1309 :=
  Indexed.check _ (.split 263167 .close (.split 524287 .close .close .close) .close) (by decide +kernel)
theorem node1317 : Closed I LiteralKeys.keys11 state1317 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close .close .close) (.split 528391 .close .close .close)) (by decide +kernel)
theorem node1328 : Closed I LiteralKeys.keys11 state1328 :=
  Indexed.check _ (.split 524287 .close (.split 2029567 .close (.invalid false) .close) (.split 528391 .close .close (.split 2029567 .close (.invalid false) .close))) (by decide +kernel)
theorem node1341 : Closed I LiteralKeys.keys11 state1341 :=
  Indexed.check _ (.split 524287 (.split 528391 .close .close .close) (.split 528391 (.split 1048573 .close .close (.invalid true)) (.split 2029567 (.split 2113567 .close .close (.split 4074991 .close (.invalid false) .close)) (.invalid false) (.split 2113567 .close .close .close)) .close) (.split 528391 .close .close .close)) (by decide +kernel)
end K19Middle.Frozen11.Short2
