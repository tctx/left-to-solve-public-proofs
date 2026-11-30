import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node461 : Closed I LiteralKeys.keys13 state461 :=
  Indexed.check _ .close (by decide +kernel)
theorem node462 : Closed I LiteralKeys.keys13 state462 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node463 : Closed I LiteralKeys.keys13 state463 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node465 : Closed I LiteralKeys.keys13 state465 :=
  Indexed.check _ .close (by decide +kernel)
theorem node467 : Closed I LiteralKeys.keys13 state467 :=
  Indexed.check _ .close (by decide +kernel)
theorem node468 : Closed I LiteralKeys.keys13 state468 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node471 : Closed I LiteralKeys.keys13 state471 :=
  Indexed.check _ (.split 263167 .close .close (.split 262111 .close (.split 524287 .close .close .close) (.invalid true))) (by decide +kernel)
theorem node481 : Closed I LiteralKeys.keys13 state481 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
end K19Middle.Frozen13.Short7
