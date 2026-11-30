import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node2 : Closed I LiteralKeys.keys13 state2 :=
  Indexed.check _ (.split 8221 .close (.invalid false) (.split 16447 .close .close .close)) (by decide +kernel)
theorem node12 : Closed I LiteralKeys.keys13 state12 :=
  Indexed.check _ .close (by decide +kernel)
theorem node14 : Closed I LiteralKeys.keys13 state14 :=
  Indexed.check _ .close (by decide +kernel)
theorem node16 : Closed I LiteralKeys.keys13 state16 :=
  Indexed.check _ .close (by decide +kernel)
theorem node17 : Closed I LiteralKeys.keys13 state17 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node20 : Closed I LiteralKeys.keys13 state20 :=
  Indexed.check _ .close (by decide +kernel)
theorem node21 : Closed I LiteralKeys.keys13 state21 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node22 : Closed I LiteralKeys.keys13 state22 :=
  Indexed.check _ (.split 262111 (.split 263167 .close .close (.split 524287 .close .close .close)) (.split 263167 .close .close (.split 524221 (.split 524287 .close .close (.split 528391 .close .close .close)) (.split 524287 .close .close (.split 528391 .close .close (.split 2499967 (.split 2113567 .close .close .close) .close (.invalid true)))) (.invalid true))) (.invalid true)) (by decide +kernel)
end K19Middle.Frozen13.Short7
