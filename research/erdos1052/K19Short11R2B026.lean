import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node2132 : Closed I LiteralKeys.keys11 state2132 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2133 : Closed I LiteralKeys.keys11 state2133 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2134 : Closed I LiteralKeys.keys11 state2134 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2135 : Closed I LiteralKeys.keys11 state2135 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2136 : Closed I LiteralKeys.keys11 state2136 :=
  Indexed.check _ (.split 524221 (.split 524287 (.split 528391 .close .close .close) .close (.split 528391 .close .close .close)) .close (.invalid true)) (by decide +kernel)
theorem node2149 : Closed I LiteralKeys.keys11 state2149 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2153 : Closed I LiteralKeys.keys11 state2153 :=
  Indexed.check _ (.split 528391 .close .close .close) (by decide +kernel)
theorem node2157 : Closed I LiteralKeys.keys11 state2157 :=
  Indexed.check _ (.split 2029567 .close (.invalid false) .close) (by decide +kernel)
end K19Middle.Frozen11.Short2
