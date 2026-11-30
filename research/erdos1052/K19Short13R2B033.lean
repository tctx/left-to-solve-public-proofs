import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1407 : Closed I LiteralKeys.keys13 state1407 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1408 : Closed I LiteralKeys.keys13 state1408 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1409 : Closed I LiteralKeys.keys13 state1409 :=
  Indexed.check _ (.split 1048447 (.split 2029567 (.split 2113567 .close .close (.split 2499967 .close (.split 4999933 (.split 16842751 .close .close .close) .close (.invalid true)) (.invalid true))) (.invalid false) (.split 2113567 (.split 2499967 .close (.split 4999933 (.split 16842751 .close .close .close) .close (.invalid true)) (.invalid true)) .close (.split 2499967 .close .close (.invalid true)))) .close (.invalid true)) (by decide +kernel)
theorem node1443 : Closed I LiteralKeys.keys13 state1443 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1448 : Closed I LiteralKeys.keys13 state1448 :=
  Indexed.check _ (.split 2113567 .close .close (.split 2499967 .close (.split 4999933 (.split 16777183 (.split 29212543 (.split 16842751 .close .close .close) .close (.invalid true)) .close (.invalid true)) .close (.invalid true)) (.invalid true))) (by decide +kernel)
theorem node1467 : Closed I LiteralKeys.keys13 state1467 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1468 : Closed I LiteralKeys.keys13 state1468 :=
  Indexed.check _ (.split 2113567 (.split 2499967 .close (.split 4999933 (.split 16777183 (.split 29212543 (.split 16842751 .close .close .close) .close (.invalid true)) .close (.invalid true)) .close (.invalid true)) (.invalid true)) .close (.split 2499967 .close .close (.invalid true))) (by decide +kernel)
theorem node1490 : Closed I LiteralKeys.keys13 state1490 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short2
