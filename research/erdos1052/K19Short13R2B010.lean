import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node474 : Closed I LiteralKeys.keys13 state474 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node475 : Closed I LiteralKeys.keys13 state475 :=
  Indexed.check _ (.split 2113567 (.split 16842751 .close .close .close) (.split 16842751 .close .close .close) .close) (by decide +kernel)
theorem node485 : Closed I LiteralKeys.keys13 state485 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node486 : Closed I LiteralKeys.keys13 state486 :=
  Indexed.check _ .close (by decide +kernel)
theorem node487 : Closed I LiteralKeys.keys13 state487 :=
  Indexed.check _ (.split 524287 .close .close (.split 528391 .close .close (.split 1048447 .close (.split 1048573 (.split 2113567 .close (.split 2029567 .close (.invalid false) .close) .close) (.invalid false) (.split 2029567 (.split 2113567 .close (.split 4074991 .close (.invalid false) .close) .close) (.invalid false) .close)) (.invalid true)))) (by decide +kernel)
theorem node517 : Closed I LiteralKeys.keys13 state517 :=
  Indexed.check _ (.split 524287 .close .close .close) (by decide +kernel)
theorem node522 : Closed I LiteralKeys.keys13 state522 :=
  Indexed.check _ .close (by decide +kernel)
theorem node523 : Closed I LiteralKeys.keys13 state523 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short2
