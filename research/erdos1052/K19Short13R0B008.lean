import K19Short13R0States
namespace K19Middle.Frozen13.Short0
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node226 : Closed I LiteralKeys.keys13 state226 :=
  Indexed.check _ .close (by decide +kernel)
theorem node228 : Closed I LiteralKeys.keys13 state228 :=
  Indexed.check _ (.split 32887 .close .close (.invalid true)) (by decide +kernel)
theorem node233 : Closed I LiteralKeys.keys13 state233 :=
  Indexed.check _ .close (by decide +kernel)
theorem node236 : Closed I LiteralKeys.keys13 state236 :=
  Indexed.check _ .close (by decide +kernel)
theorem node238 : Closed I LiteralKeys.keys13 state238 :=
  Indexed.check _ (.split 263167 .close .close .close) (by decide +kernel)
theorem node242 : Closed I LiteralKeys.keys13 state242 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node244 : Closed I LiteralKeys.keys13 state244 :=
  Indexed.check _ .close (by decide +kernel)
theorem node246 : Closed I LiteralKeys.keys13 state246 :=
  Indexed.check _ (.split 524287 .close .close (.split 528391 .close .close .close)) (by decide +kernel)
end K19Middle.Frozen13.Short0
