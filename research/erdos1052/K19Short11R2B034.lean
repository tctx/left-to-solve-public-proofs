import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node2865 : Closed I LiteralKeys.keys11 state2865 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node2866 : Closed I LiteralKeys.keys11 state2866 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2867 : Closed I LiteralKeys.keys11 state2867 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2868 : Closed I LiteralKeys.keys11 state2868 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2869 : Closed I LiteralKeys.keys11 state2869 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2870 : Closed I LiteralKeys.keys11 state2870 :=
  Indexed.check _ (.split 524287 (.split 528391 (.split 622477 (.split 2029567 (.split 2113567 .close .close (.split 4074991 (.split 16842751 .close .close .close) (.invalid false) (.split 16842751 .close .close .close))) (.invalid false) (.split 2113567 (.split 16842751 .close .close .close) .close .close)) .close (.invalid true)) .close .close) .close .close) (by decide +kernel)
theorem node2901 : Closed I LiteralKeys.keys11 state2901 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2902 : Closed I LiteralKeys.keys11 state2902 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen11.Short2
