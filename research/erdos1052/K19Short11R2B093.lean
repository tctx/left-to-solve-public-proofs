import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node7257 : Closed I LiteralKeys.keys11 state7257 :=
  Indexed.check _ .close (by decide +kernel)
theorem node7258 : Closed I LiteralKeys.keys11 state7258 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node7261 : Closed I LiteralKeys.keys11 state7261 :=
  Indexed.check _ .close (by decide +kernel)
theorem node7265 : Closed I LiteralKeys.keys11 state7265 :=
  Indexed.check _ (.split 524287 .close .close .close) (by decide +kernel)
theorem node7269 : Closed I LiteralKeys.keys11 state7269 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close .close .close) (.split 528391 (.split 2029567 .close (.invalid false) .close) .close (.split 2509861 .close .close (.invalid true)))) (by decide +kernel)
theorem node7286 : Closed I LiteralKeys.keys11 state7286 :=
  Indexed.check _ (.split 528391 .close .close .close) (by decide +kernel)
theorem node7291 : Closed I LiteralKeys.keys11 state7291 :=
  Indexed.check _ .close (by decide +kernel)
theorem node7292 : Closed I LiteralKeys.keys11 state7292 :=
  Indexed.check _ (.split 1048573 (.split 2509861 .close .close (.invalid true)) (.split 2029567 (.split 2113567 (.split 2509861 (.split 4998823 (.split 16842751 .close .close .close) .close (.invalid true)) (.split 29326783 (.split 16842751 .close .close .close) .close (.invalid true)) (.invalid true)) .close .close) (.invalid false) .close) (.invalid true)) (by decide +kernel)
end K19Middle.Frozen11.Short2
