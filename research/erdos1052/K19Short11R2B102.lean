import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node8000 : Closed I LiteralKeys.keys11 state8000 :=
  Indexed.check _ .close (by decide +kernel)
theorem node8001 : Closed I LiteralKeys.keys11 state8001 :=
  Indexed.check _ (.split 263167 (.split 524287 (.split 528391 (.split 2113567 .close .close .close) .close .close) .close .close) .close .close) (by decide +kernel)
theorem node8014 : Closed I LiteralKeys.keys11 state8014 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node8015 : Closed I LiteralKeys.keys11 state8015 :=
  Indexed.check _ (.split 263167 (.split 524287 (.split 528391 (.split 2113567 .close .close .close) .close .close) .close .close) .close .close) (by decide +kernel)
theorem node8028 : Closed I LiteralKeys.keys11 state8028 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node8029 : Closed I LiteralKeys.keys11 state8029 :=
  Indexed.check _ .close (by decide +kernel)
theorem node8030 : Closed I LiteralKeys.keys11 state8030 :=
  Indexed.check _ .close (by decide +kernel)
theorem node8031 : Closed I LiteralKeys.keys11 state8031 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen11.Short2
