import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node3147 : Closed I LiteralKeys.keys11 state3147 :=
  Indexed.check _ .close (by decide +kernel)
theorem node3148 : Closed I LiteralKeys.keys11 state3148 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node3149 : Closed I LiteralKeys.keys11 state3149 :=
  Indexed.check _ (.split 228223 (.split 263167 (.split 524287 (.split 528391 (.split 2029567 (.split 2113567 .close .close (.split 4074991 .close (.invalid false) .close)) (.invalid false) (.split 2113567 .close .close .close)) .close .close) .close .close) .close .close) .close (.invalid true)) (by decide +kernel)
theorem node3174 : Closed I LiteralKeys.keys11 state3174 :=
  Indexed.check _ .close (by decide +kernel)
theorem node3175 : Closed I LiteralKeys.keys11 state3175 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node3176 : Closed I LiteralKeys.keys11 state3176 :=
  Indexed.check _ .close (by decide +kernel)
theorem node3177 : Closed I LiteralKeys.keys11 state3177 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node3178 : Closed I LiteralKeys.keys11 state3178 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen11.Short2
