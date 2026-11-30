import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node4013 : Closed I LiteralKeys.keys11 state4013 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4014 : Closed I LiteralKeys.keys11 state4014 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4015 : Closed I LiteralKeys.keys11 state4015 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4017 : Closed I LiteralKeys.keys11 state4017 :=
  Indexed.check _ (.split 528391 .close (.split 1048447 (.split 2029567 (.split 2113567 .close (.split 4074991 .close (.invalid false) .close) .close) (.invalid false) .close) (.invalid false) .close) .close) (by decide +kernel)
theorem node4033 : Closed I LiteralKeys.keys11 state4033 :=
  Indexed.check _ (.split 528391 (.split 1048447 (.split 2029567 (.split 2113567 (.split 4074991 .close (.invalid false) .close) (.split 4074991 .close (.invalid false) .close) .close) (.invalid false) .close) (.invalid false) .close) .close .close) (by decide +kernel)
theorem node4052 : Closed I LiteralKeys.keys11 state4052 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4053 : Closed I LiteralKeys.keys11 state4053 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node4055 : Closed I LiteralKeys.keys11 state4055 :=
  Indexed.check _ (.split 524221 (.split 524287 (.split 528391 .close (.split 2029567 (.split 2113567 .close (.split 4074991 .close (.invalid false) .close) .close) (.invalid false) .close) .close) (.split 528391 (.split 2029567 (.split 2113567 (.split 4074991 .close (.invalid false) .close) (.split 4074991 .close (.invalid false) .close) .close) (.invalid false) .close) .close .close) .close) (.invalid false) .close) (by decide +kernel)
end K19Middle.Frozen11.Short2
