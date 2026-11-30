import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1075 : Closed I LiteralKeys.keys13 state1075 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1078 : Closed I LiteralKeys.keys13 state1078 :=
  Indexed.check _ (.split 528391 .close (.split 2113567 .close (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) .close) .close) (by decide +kernel)
theorem node1094 : Closed I LiteralKeys.keys13 state1094 :=
  Indexed.check _ (.split 2113567 .close .close (.split 4194271 .close (.invalid false) (.split 16842751 .close .close .close))) (by decide +kernel)
theorem node1104 : Closed I LiteralKeys.keys13 state1104 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1106 : Closed I LiteralKeys.keys13 state1106 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1108 : Closed I LiteralKeys.keys13 state1108 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1110 : Closed I LiteralKeys.keys13 state1110 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1111 : Closed I LiteralKeys.keys13 state1111 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
end K19Middle.Frozen13.Short2
