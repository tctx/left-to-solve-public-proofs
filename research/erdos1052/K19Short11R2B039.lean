import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node3227 : Closed I LiteralKeys.keys11 state3227 :=
  Indexed.check _ .close (by decide +kernel)
theorem node3230 : Closed I LiteralKeys.keys11 state3230 :=
  Indexed.check _ (.split 262111 (.split 263167 .close .close .close) (.invalid false) (.split 263167 .close (.split 524287 .close .close .close) (.split 524287 .close .close .close))) (by decide +kernel)
theorem node3247 : Closed I LiteralKeys.keys11 state3247 :=
  Indexed.check _ (.split 263167 .close (.split 524287 .close .close .close) (.split 524287 .close .close .close)) (by decide +kernel)
theorem node3257 : Closed I LiteralKeys.keys11 state3257 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node3259 : Closed I LiteralKeys.keys11 state3259 :=
  Indexed.check _ (.split 524287 .close .close (.split 528391 .close .close .close)) (by decide +kernel)
theorem node3266 : Closed I LiteralKeys.keys11 state3266 :=
  Indexed.check _ (.split 524221 (.split 524287 .close (.split 2029567 .close (.invalid false) .close) (.split 528391 .close .close .close)) (.invalid false) (.split 524287 .close (.split 528391 (.split 2029567 .close (.invalid false) .close) .close .close) (.split 528391 .close .close .close))) (by decide +kernel)
theorem node3292 : Closed I LiteralKeys.keys11 state3292 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close .close .close) (.split 528391 .close (.split 2029567 .close (.invalid false) .close) .close)) (by decide +kernel)
theorem node3305 : Closed I LiteralKeys.keys11 state3305 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
end K19Middle.Frozen11.Short2
