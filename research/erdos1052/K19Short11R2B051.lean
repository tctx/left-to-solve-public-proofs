import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node4089 : Closed I LiteralKeys.keys11 state4089 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4090 : Closed I LiteralKeys.keys11 state4090 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4091 : Closed I LiteralKeys.keys11 state4091 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node4095 : Closed I LiteralKeys.keys11 state4095 :=
  Indexed.check _ (.split 524287 .close .close .close) (by decide +kernel)
theorem node4100 : Closed I LiteralKeys.keys11 state4100 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4102 : Closed I LiteralKeys.keys11 state4102 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4104 : Closed I LiteralKeys.keys11 state4104 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4105 : Closed I LiteralKeys.keys11 state4105 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
end K19Middle.Frozen11.Short2
