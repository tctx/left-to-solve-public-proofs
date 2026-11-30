import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node342 : Closed I LiteralKeys.keys13 state342 :=
  Indexed.check _ .close (by decide +kernel)
theorem node343 : Closed I LiteralKeys.keys13 state343 :=
  Indexed.check _ (.split 1082142703 (.split 2164293631 .close (.split 2147483647 (.split 4311744511 .close .close .close) (.split 4311744511 .close .close .close) .close) .close) (.split 2147483647 (.split 2164293631 (.split 4311744511 .close .close .close) (.split 4311744511 .close .close .close) .close) (.split 2164293631 (.split 4311744511 .close .close .close) .close .close) .close) (.invalid true)) (by decide +kernel)
theorem node377 : Closed I LiteralKeys.keys13 state377 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node378 : Closed I LiteralKeys.keys13 state378 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node379 : Closed I LiteralKeys.keys13 state379 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node380 : Closed I LiteralKeys.keys13 state380 :=
  Indexed.check _ .close (by decide +kernel)
theorem node381 : Closed I LiteralKeys.keys13 state381 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node382 : Closed I LiteralKeys.keys13 state382 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short7
