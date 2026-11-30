import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node5146 : Closed I LiteralKeys.keys11 state5146 :=
  Indexed.check _ .close (by decide +kernel)
theorem node5148 : Closed I LiteralKeys.keys11 state5148 :=
  Indexed.check _ .close (by decide +kernel)
theorem node5151 : Closed I LiteralKeys.keys11 state5151 :=
  Indexed.check _ (.split 263167 .close (.split 524287 .close .close .close) (.split 262111 .close (.invalid false) (.split 524287 .close .close .close))) (by decide +kernel)
theorem node5165 : Closed I LiteralKeys.keys11 state5165 :=
  Indexed.check _ (.split 263167 .close (.split 524287 .close .close .close) (.split 524287 .close .close .close)) (by decide +kernel)
theorem node5175 : Closed I LiteralKeys.keys11 state5175 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node5177 : Closed I LiteralKeys.keys11 state5177 :=
  Indexed.check _ (.split 524287 .close .close .close) (by decide +kernel)
theorem node5182 : Closed I LiteralKeys.keys11 state5182 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close .close .close) (.split 528391 .close .close .close)) (by decide +kernel)
theorem node5192 : Closed I LiteralKeys.keys11 state5192 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
end K19Middle.Frozen11.Short2
