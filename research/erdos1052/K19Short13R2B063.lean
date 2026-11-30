import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node2756 : Closed I LiteralKeys.keys13 state2756 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2757 : Closed I LiteralKeys.keys13 state2757 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2758 : Closed I LiteralKeys.keys13 state2758 :=
  Indexed.check _ (.split 228223 (.split 263167 .close .close (.split 524287 .close .close (.split 528391 .close (.split 2029567 .close (.invalid false) .close) .close))) .close (.invalid true)) (by decide +kernel)
theorem node2774 : Closed I LiteralKeys.keys13 state2774 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2775 : Closed I LiteralKeys.keys13 state2775 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2778 : Closed I LiteralKeys.keys13 state2778 :=
  Indexed.check _ (.split 131071 .close .close .close) (by decide +kernel)
theorem node2785 : Closed I LiteralKeys.keys13 state2785 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2787 : Closed I LiteralKeys.keys13 state2787 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short2
