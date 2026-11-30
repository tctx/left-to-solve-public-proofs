import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node8045 : Closed I LiteralKeys.keys11 state8045 :=
  Indexed.check _ .close (by decide +kernel)
theorem node8048 : Closed I LiteralKeys.keys11 state8048 :=
  Indexed.check _ (.split 262111 (.split 263167 (.split 524287 (.split 528391 .close .close .close) (.split 528391 .close .close (.split 1048447 (.split 2113567 .close .close .close) (.invalid false) .close)) (.split 528391 .close (.split 1048447 (.split 1048573 (.split 2113567 .close .close .close) (.invalid false) .close) (.invalid false) .close) .close)) .close .close) (.invalid false) .close) (by decide +kernel)
theorem node8082 : Closed I LiteralKeys.keys11 state8082 :=
  Indexed.check _ .close (by decide +kernel)
theorem node8083 : Closed I LiteralKeys.keys11 state8083 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node8084 : Closed I LiteralKeys.keys11 state8084 :=
  Indexed.check _ .close (by decide +kernel)
theorem node8085 : Closed I LiteralKeys.keys11 state8085 :=
  Indexed.check _ .close (by decide +kernel)
theorem node8086 : Closed I LiteralKeys.keys11 state8086 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node8087 : Closed I LiteralKeys.keys11 state8087 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen11.Short2
