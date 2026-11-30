import K19Short13R15States
namespace K19Middle.Frozen13.Short15
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1147 : Closed I LiteralKeys.keys13 state1147 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1148 : Closed I LiteralKeys.keys13 state1148 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1149 : Closed I LiteralKeys.keys13 state1149 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1150 : Closed I LiteralKeys.keys13 state1150 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1151 : Closed I LiteralKeys.keys13 state1151 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1156 : Closed I LiteralKeys.keys13 state1156 :=
  Indexed.check _ (.split 263071 (.split 228223 .close (.invalid false) .close) (.invalid false) .close) (by decide +kernel)
theorem node1163 : Closed I LiteralKeys.keys13 state1163 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1165 : Closed I LiteralKeys.keys13 state1165 :=
  Indexed.check _ (.split 228223 (.split 262111 .close (.split 263071 (.split 263167 .close (.split 524221 (.split 524287 .close (.split 528391 .close (.split 1048573 .close .close (.invalid true)) .close) .close) (.split 524287 .close (.split 528391 (.split 1048573 .close .close (.invalid true)) .close .close) .close) (.invalid true)) .close) (.invalid false) .close) (.invalid true)) (.invalid false) .close) (by decide +kernel)
end K19Middle.Frozen13.Short15
