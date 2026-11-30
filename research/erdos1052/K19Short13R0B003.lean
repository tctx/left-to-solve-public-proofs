import K19Short13R0States
namespace K19Middle.Frozen13.Short0
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node95 : Closed I LiteralKeys.keys13 state95 :=
  Indexed.check _ .close (by decide +kernel)
theorem node98 : Closed I LiteralKeys.keys13 state98 :=
  Indexed.check _ .close (by decide +kernel)
theorem node101 : Closed I LiteralKeys.keys13 state101 :=
  Indexed.check _ .close (by decide +kernel)
theorem node102 : Closed I LiteralKeys.keys13 state102 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node104 : Closed I LiteralKeys.keys13 state104 :=
  Indexed.check _ (.split 134742007 .close (.split 269484013 .close (.split 278590183 .close .close (.invalid true)) (.invalid true)) (.invalid true)) (by decide +kernel)
theorem node117 : Closed I LiteralKeys.keys13 state117 :=
  Indexed.check _ (.split 2147483647 .close .close (.split 2164293631 .close .close .close)) (by decide +kernel)
theorem node124 : Closed I LiteralKeys.keys13 state124 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node126 : Closed I LiteralKeys.keys13 state126 :=
  Indexed.check _ (.split 2147483647 .close (.split 2164293631 .close (.split 4311744511 .close .close .close) .close) .close) (by decide +kernel)
end K19Middle.Frozen13.Short0
