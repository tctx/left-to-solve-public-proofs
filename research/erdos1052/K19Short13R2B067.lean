import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node2927 : Closed I LiteralKeys.keys13 state2927 :=
  Indexed.check _ (.split 524287 .close .close (.split 528391 .close .close .close)) (by decide +kernel)
theorem node2934 : Closed I LiteralKeys.keys13 state2934 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2936 : Closed I LiteralKeys.keys13 state2936 :=
  Indexed.check _ (.split 528391 .close (.split 2113567 .close .close .close) .close) (by decide +kernel)
theorem node2943 : Closed I LiteralKeys.keys13 state2943 :=
  Indexed.check _ (.split 528391 (.split 1048573 (.split 2113567 .close .close .close) (.split 2113567 .close .close (.split 2499967 (.split 4194271 (.split 16842751 .close .close (.split 29326783 (.split 80311471 .close .close (.invalid true)) .close (.invalid true))) (.invalid false) .close) .close (.invalid true))) (.invalid true)) .close .close) (by decide +kernel)
theorem node2971 : Closed I LiteralKeys.keys13 state2971 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2972 : Closed I LiteralKeys.keys13 state2972 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2973 : Closed I LiteralKeys.keys13 state2973 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2974 : Closed I LiteralKeys.keys13 state2974 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen13.Short2
