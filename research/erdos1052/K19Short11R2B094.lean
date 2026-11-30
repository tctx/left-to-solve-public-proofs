import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node7320 : Closed I LiteralKeys.keys11 state7320 :=
  Indexed.check _ (.split 2029567 .close (.invalid false) (.split 2113567 .close .close .close)) (by decide +kernel)
theorem node7327 : Closed I LiteralKeys.keys11 state7327 :=
  Indexed.check _ (.split 528391 .close (.split 1048573 (.split 2029567 .close (.invalid false) (.split 2113567 .close .close .close)) (.invalid false) (.split 2029567 (.split 2113567 (.split 4074991 .close (.invalid false) .close) .close .close) (.invalid false) .close)) .close) (by decide +kernel)
theorem node7351 : Closed I LiteralKeys.keys11 state7351 :=
  Indexed.check _ .close (by decide +kernel)
theorem node7352 : Closed I LiteralKeys.keys11 state7352 :=
  Indexed.check _ (.split 528391 .close .close .close) (by decide +kernel)
theorem node7356 : Closed I LiteralKeys.keys11 state7356 :=
  Indexed.check _ (.split 528391 (.split 2029567 .close (.invalid false) (.split 2113567 .close .close .close)) .close (.split 1048573 (.split 2029567 (.split 2113567 (.split 2509861 .close .close (.invalid true)) (.split 2509861 (.split 4998823 (.split 16842751 .close .close .close) .close (.invalid true)) .close (.invalid true)) .close) (.invalid false) .close) (.invalid false) .close)) (by decide +kernel)
theorem node7387 : Closed I LiteralKeys.keys11 state7387 :=
  Indexed.check _ .close (by decide +kernel)
theorem node7388 : Closed I LiteralKeys.keys11 state7388 :=
  Indexed.check _ (.split 524287 (.split 528391 (.split 2029567 (.split 2113567 (.split 2509861 .close .close (.invalid true)) (.split 2509861 (.split 4998823 (.split 16842751 .close .close .close) .close (.invalid true)) .close (.invalid true)) .close) (.invalid false) .close) .close .close) .close .close) (by decide +kernel)
theorem node7413 : Closed I LiteralKeys.keys11 state7413 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen11.Short2
