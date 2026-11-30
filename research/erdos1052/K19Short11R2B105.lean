import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node8088 : Closed I LiteralKeys.keys11 state8088 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node8089 : Closed I LiteralKeys.keys11 state8089 :=
  Indexed.check _ .close (by decide +kernel)
theorem node8090 : Closed I LiteralKeys.keys11 state8090 :=
  Indexed.check _ .close (by decide +kernel)
theorem node8091 : Closed I LiteralKeys.keys11 state8091 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node8092 : Closed I LiteralKeys.keys11 state8092 :=
  Indexed.check _ .close (by decide +kernel)
theorem node8093 : Closed I LiteralKeys.keys11 state8093 :=
  Indexed.check _ .close (by decide +kernel)
theorem node8094 : Closed I LiteralKeys.keys11 state8094 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen11.Short2
