import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node830 : Closed I LiteralKeys.keys13 state830 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node831 : Closed I LiteralKeys.keys13 state831 :=
  Indexed.check _ .close (by decide +kernel)
theorem node832 : Closed I LiteralKeys.keys13 state832 :=
  Indexed.check _ .close (by decide +kernel)
theorem node833 : Closed I LiteralKeys.keys13 state833 :=
  Indexed.check _ .close (by decide +kernel)
theorem node834 : Closed I LiteralKeys.keys13 state834 :=
  Indexed.check _ .close (by decide +kernel)
theorem node835 : Closed I LiteralKeys.keys13 state835 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node836 : Closed I LiteralKeys.keys13 state836 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node840 : Closed I LiteralKeys.keys13 state840 :=
  Indexed.check _ (.split 524287 .close .close .close) (by decide +kernel)
end K19Middle.Frozen13.Short2
