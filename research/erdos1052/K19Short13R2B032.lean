import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1346 : Closed I LiteralKeys.keys13 state1346 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1347 : Closed I LiteralKeys.keys13 state1347 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1348 : Closed I LiteralKeys.keys13 state1348 :=
  Indexed.check _ (.split 2029567 .close (.invalid false) .close) (by decide +kernel)
theorem node1355 : Closed I LiteralKeys.keys13 state1355 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1357 : Closed I LiteralKeys.keys13 state1357 :=
  Indexed.check _ (.split 2113567 .close .close (.split 4194271 .close (.invalid false) (.split 16842751 .close .close .close))) (by decide +kernel)
theorem node1367 : Closed I LiteralKeys.keys13 state1367 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1369 : Closed I LiteralKeys.keys13 state1369 :=
  Indexed.check _ (.split 2113567 .close .close .close) (by decide +kernel)
theorem node1373 : Closed I LiteralKeys.keys13 state1373 :=
  Indexed.check _ (.split 2113567 .close (.split 2499967 .close (.split 4194271 .close (.invalid false) (.split 4999933 (.split 16842751 (.split 33554167 .close (.invalid false) (.split 64946143 (.split 2147483647 .close (.split 2164293631 .close .close .close) .close) (.invalid false) .close)) .close .close) .close (.invalid true))) (.invalid true)) (.split 4194271 (.split 16842751 .close .close .close) (.invalid false) .close)) (by decide +kernel)
end K19Middle.Frozen13.Short2
