import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node2975 : Closed I LiteralKeys.keys13 state2975 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2976 : Closed I LiteralKeys.keys13 state2976 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2977 : Closed I LiteralKeys.keys13 state2977 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2978 : Closed I LiteralKeys.keys13 state2978 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2979 : Closed I LiteralKeys.keys13 state2979 :=
  Indexed.check _ (.split 16381 (.split 16447 .close .close .close) (.invalid false) .close) (by decide +kernel)
end K19Middle.Frozen13.Short2
