import K19Short13R0States
namespace K19Middle.Frozen13.Short0
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node410 : Closed I LiteralKeys.keys13 state410 :=
  Indexed.check _ (.split 528391 .close .close .close) (by decide +kernel)
theorem node415 : Closed I LiteralKeys.keys13 state415 :=
  Indexed.check _ .close (by decide +kernel)
theorem node416 : Closed I LiteralKeys.keys13 state416 :=
  Indexed.check _ .close (by decide +kernel)
theorem node418 : Closed I LiteralKeys.keys13 state418 :=
  Indexed.check _ (.split 2029567 (.split 2113567 .close (.split 2499967 .close (.split 16842751 .close .close .close) (.invalid true)) .close) (.split 2113567 .close (.split 16842751 .close .close .close) .close) (.invalid true)) (by decide +kernel)
theorem node437 : Closed I LiteralKeys.keys13 state437 :=
  Indexed.check _ (.split 2029567 (.split 2113567 (.split 16842751 .close .close .close) (.split 16842751 .close .close .close) .close) (.split 2113567 (.split 16842751 .close .close .close) .close .close) (.invalid true)) (by decide +kernel)
theorem node456 : Closed I LiteralKeys.keys13 state456 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node457 : Closed I LiteralKeys.keys13 state457 :=
  Indexed.check _ (.split 528391 .close (.split 1048573 (.split 2029567 .close (.split 2113567 .close (.split 16777183 (.split 16842751 .close .close .close) (.invalid false) .close) .close) (.invalid true)) (.invalid false) .close) .close) (by decide +kernel)
theorem node476 : Closed I LiteralKeys.keys13 state476 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short0
