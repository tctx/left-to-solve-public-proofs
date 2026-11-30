import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node569 : Closed I LiteralKeys.keys13 state569 :=
  Indexed.check _ (.split 2113567 .close (.split 2499967 .close (.split 4194271 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) (.invalid true)) .close) (by decide +kernel)
theorem node582 : Closed I LiteralKeys.keys13 state582 :=
  Indexed.check _ (.split 2113567 (.split 2499967 .close (.split 4194271 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) (.invalid true)) (.split 2499967 (.split 4194271 .close (.split 16842751 .close .close .close) (.invalid true)) .close (.invalid true)) .close) (by decide +kernel)
theorem node604 : Closed I LiteralKeys.keys13 state604 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node605 : Closed I LiteralKeys.keys13 state605 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node606 : Closed I LiteralKeys.keys13 state606 :=
  Indexed.check _ .close (by decide +kernel)
theorem node607 : Closed I LiteralKeys.keys13 state607 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node608 : Closed I LiteralKeys.keys13 state608 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node611 : Closed I LiteralKeys.keys13 state611 :=
  Indexed.check _ (.split 524287 .close .close (.split 528391 .close .close (.split 1048573 (.split 2029567 .close (.invalid false) (.split 2113567 .close .close .close)) (.invalid false) .close))) (by decide +kernel)
end K19Middle.Frozen13.Short7
