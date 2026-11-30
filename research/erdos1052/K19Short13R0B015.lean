import K19Short13R0States
namespace K19Middle.Frozen13.Short0
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node604 : Closed I LiteralKeys.keys13 state604 :=
  Indexed.check _ .close (by decide +kernel)
theorem node605 : Closed I LiteralKeys.keys13 state605 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node607 : Closed I LiteralKeys.keys13 state607 :=
  Indexed.check _ (.split 134742007 .close (.split 234600007 (.split 269484013 .close (.split 278590183 .close .close (.invalid true)) (.invalid true)) (.split 269484013 .close .close (.invalid true)) (.invalid true)) (.invalid true)) (by decide +kernel)
theorem node627 : Closed I LiteralKeys.keys13 state627 :=
  Indexed.check _ .close (by decide +kernel)
theorem node629 : Closed I LiteralKeys.keys13 state629 :=
  Indexed.check _ (.split 2164293631 .close (.split 2147483647 .close .close (.split 4311744511 .close .close .close)) .close) (by decide +kernel)
theorem node639 : Closed I LiteralKeys.keys13 state639 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node641 : Closed I LiteralKeys.keys13 state641 :=
  Indexed.check _ (.split 2164293631 .close (.split 4311744511 .close .close .close) .close) (by decide +kernel)
theorem node649 : Closed I LiteralKeys.keys13 state649 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short0
