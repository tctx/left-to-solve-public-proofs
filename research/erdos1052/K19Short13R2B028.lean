import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1114 : Closed I LiteralKeys.keys13 state1114 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1116 : Closed I LiteralKeys.keys13 state1116 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1118 : Closed I LiteralKeys.keys13 state1118 :=
  Indexed.check _ (.split 33554167 .close (.invalid false) (.split 64946143 (.split 134742007 .close (.split 269484013 (.split 1073733343 (.split 2147483647 .close .close (.split 2164293631 .close .close (.split 4311744511 .close .close (.split 4328587261 .close (.invalid false) .close)))) (.invalid false) (.split 2147483647 (.split 2164293631 .close .close .close) .close .close)) .close (.invalid true)) (.invalid true)) (.invalid false) .close)) (by decide +kernel)
theorem node1152 : Closed I LiteralKeys.keys13 state1152 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1153 : Closed I LiteralKeys.keys13 state1153 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1154 : Closed I LiteralKeys.keys13 state1154 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1155 : Closed I LiteralKeys.keys13 state1155 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1156 : Closed I LiteralKeys.keys13 state1156 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short2
