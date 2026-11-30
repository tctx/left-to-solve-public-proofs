import K19Short13R15States
namespace K19Middle.Frozen13.Short15
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node474 : Closed I LiteralKeys.keys13 state474 :=
  Indexed.check _ .close (by decide +kernel)
theorem node475 : Closed I LiteralKeys.keys13 state475 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node476 : Closed I LiteralKeys.keys13 state476 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node477 : Closed I LiteralKeys.keys13 state477 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node480 : Closed I LiteralKeys.keys13 state480 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close .close (.split 1048447 .close (.split 1048573 .close (.split 2029567 (.split 2096893 (.split 2113567 .close (.split 2499967 .close (.invalid false) (.split 4074991 (.split 4999933 (.split 16842751 .close .close (.split 29212543 .close (.invalid false) .close)) (.invalid false) .close) (.invalid false) .close)) .close) (.split 4194271 (.split 2113567 .close .close .close) .close (.invalid true)) (.invalid true)) (.invalid false) .close) (.invalid true)) (.invalid true))) .close) (by decide +kernel)
theorem node523 : Closed I LiteralKeys.keys13 state523 :=
  Indexed.check _ (.split 524287 (.split 528391 .close .close (.split 1048447 (.split 2029567 (.split 2113567 .close (.split 2499967 .close (.invalid false) (.split 4194271 .close (.split 33554167 (.split 16842751 .close .close .close) .close (.invalid true)) (.invalid true))) .close) (.invalid false) .close) .close (.invalid true))) .close (.split 528391 (.split 1048447 (.split 1048573 (.split 2029567 (.split 2113567 .close (.split 2499967 .close (.invalid false) (.split 4074991 (.split 4194271 .close (.split 33554167 (.split 16842751 .close .close .close) .close (.invalid true)) (.invalid true)) (.invalid false) .close)) .close) (.invalid false) .close) (.invalid false) .close) .close (.invalid true)) .close .close)) (by decide +kernel)
theorem node581 : Closed I LiteralKeys.keys13 state581 :=
  Indexed.check _ .close (by decide +kernel)
theorem node585 : Closed I LiteralKeys.keys13 state585 :=
  Indexed.check _ (.split 528391 .close .close (.split 2029567 (.split 2113567 .close (.split 2499967 .close (.invalid false) (.split 4074991 (.split 4999933 (.split 16842751 .close .close (.split 29212543 .close (.invalid false) .close)) (.invalid false) .close) (.invalid false) .close)) .close) (.invalid false) .close)) (by decide +kernel)
end K19Middle.Frozen13.Short15
