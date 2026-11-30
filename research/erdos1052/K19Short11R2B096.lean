import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node7464 : Closed I LiteralKeys.keys11 state7464 :=
  Indexed.check _ .close (by decide +kernel)
theorem node7466 : Closed I LiteralKeys.keys11 state7466 :=
  Indexed.check _ .close (by decide +kernel)
theorem node7468 : Closed I LiteralKeys.keys11 state7468 :=
  Indexed.check _ .close (by decide +kernel)
theorem node7470 : Closed I LiteralKeys.keys11 state7470 :=
  Indexed.check _ (.split 228223 (.split 263167 .close (.split 524287 .close .close .close) .close) (.split 263167 (.split 524287 .close .close .close) (.split 524287 .close .close (.split 528391 .close .close .close)) (.split 524287 .close (.split 528391 .close .close .close) (.split 528391 .close .close .close))) (.invalid true)) (by decide +kernel)
theorem node7503 : Closed I LiteralKeys.keys11 state7503 :=
  Indexed.check _ (.split 524287 .close .close (.split 528391 .close .close .close)) (by decide +kernel)
theorem node7510 : Closed I LiteralKeys.keys11 state7510 :=
  Indexed.check _ (.split 524287 (.split 528391 .close (.split 2113567 .close .close .close) .close) (.split 528391 (.split 2113567 .close .close .close) .close .close) (.split 528391 (.split 1048573 .close (.invalid false) (.split 2113567 (.split 16842751 .close .close .close) (.split 16842751 .close .close .close) .close)) .close .close)) (by decide +kernel)
theorem node7541 : Closed I LiteralKeys.keys11 state7541 :=
  Indexed.check _ (.split 524287 (.split 528391 .close .close .close) (.split 528391 .close .close .close) .close) (by decide +kernel)
theorem node7551 : Closed I LiteralKeys.keys11 state7551 :=
  Indexed.check _ (.split 263167 (.split 524287 (.split 528391 .close (.split 2113567 .close .close .close) .close) (.split 528391 (.split 2113567 .close .close .close) .close .close) .close) .close .close) (by decide +kernel)
end K19Middle.Frozen11.Short2
