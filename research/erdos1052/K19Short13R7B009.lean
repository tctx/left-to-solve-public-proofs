import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node400 : Closed I LiteralKeys.keys13 state400 :=
  Indexed.check _ .close (by decide +kernel)
theorem node401 : Closed I LiteralKeys.keys13 state401 :=
  Indexed.check _ (.split 528391 (.split 1048447 (.split 1048573 (.split 2499967 (.split 2113567 .close .close .close) .close (.invalid true)) .close (.invalid true)) .close (.invalid true)) .close .close) (by decide +kernel)
theorem node417 : Closed I LiteralKeys.keys13 state417 :=
  Indexed.check _ .close (by decide +kernel)
theorem node418 : Closed I LiteralKeys.keys13 state418 :=
  Indexed.check _ .close (by decide +kernel)
theorem node421 : Closed I LiteralKeys.keys13 state421 :=
  Indexed.check _ (.split 524287 (.split 528391 .close (.split 2499967 (.split 2113567 .close .close .close) .close (.invalid true)) .close) (.split 528391 (.split 1048573 (.split 2499967 (.split 2113567 .close .close .close) .close (.invalid true)) .close (.invalid true)) .close .close) .close) (by decide +kernel)
theorem node446 : Closed I LiteralKeys.keys13 state446 :=
  Indexed.check _ (.split 524287 (.split 528391 (.split 2499967 (.split 2113567 .close .close .close) .close (.invalid true)) .close .close) .close .close) (by decide +kernel)
theorem node459 : Closed I LiteralKeys.keys13 state459 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node460 : Closed I LiteralKeys.keys13 state460 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short7
