import K19Short13R0States
namespace K19Middle.Frozen13.Short0
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node703 : Closed I LiteralKeys.keys13 state703 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node704 : Closed I LiteralKeys.keys13 state704 :=
  Indexed.check _ .close (by decide +kernel)
theorem node705 : Closed I LiteralKeys.keys13 state705 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node706 : Closed I LiteralKeys.keys13 state706 :=
  Indexed.check _ .close (by decide +kernel)
theorem node707 : Closed I LiteralKeys.keys13 state707 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node708 : Closed I LiteralKeys.keys13 state708 :=
  Indexed.check _ .close (by decide +kernel)
theorem node709 : Closed I LiteralKeys.keys13 state709 :=
  Indexed.check _ (.split 2113567 (.split 2499967 .close .close (.invalid true)) .close .close) (by decide +kernel)
theorem node716 : Closed I LiteralKeys.keys13 state716 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen13.Short0
