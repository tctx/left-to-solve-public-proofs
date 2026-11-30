import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node2500 : Closed I LiteralKeys.keys13 state2500 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2502 : Closed I LiteralKeys.keys13 state2502 :=
  Indexed.check _ (.split 2029567 (.split 2113567 .close .close .close) (.invalid false) (.split 2113567 .close (.split 2499967 .close (.split 4194271 .close (.invalid false) (.split 16842751 .close .close (.split 33554167 (.split 64946143 (.split 134742007 .close (.invalid false) .close) (.invalid false) .close) (.invalid false) .close))) (.invalid true)) .close)) (by decide +kernel)
theorem node2531 : Closed I LiteralKeys.keys13 state2531 :=
  Indexed.check _ (.split 2113567 .close .close (.split 2499967 (.split 29326783 (.split 16842751 (.split 80311471 .close .close (.invalid true)) .close (.split 80311471 .close .close (.invalid true))) .close (.invalid true)) .close (.invalid true))) (by decide +kernel)
theorem node2550 : Closed I LiteralKeys.keys13 state2550 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node2551 : Closed I LiteralKeys.keys13 state2551 :=
  Indexed.check _ (.split 2113567 (.split 2499967 (.split 4194271 .close (.invalid false) (.split 16842751 .close .close (.split 29326783 (.split 80311471 .close .close (.invalid true)) .close (.invalid true)))) .close (.invalid true)) .close .close) (by decide +kernel)
theorem node2570 : Closed I LiteralKeys.keys13 state2570 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2571 : Closed I LiteralKeys.keys13 state2571 :=
  Indexed.check _ (.split 528391 .close (.split 2113567 .close (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) .close) .close) (by decide +kernel)
theorem node2584 : Closed I LiteralKeys.keys13 state2584 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short2
