import K19Short13R0States
namespace K19Middle.Frozen13.Short0
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1143 : Closed I LiteralKeys.keys13 state1143 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1145 : Closed I LiteralKeys.keys13 state1145 :=
  Indexed.check _ (.split 2147483647 .close (.split 2164293631 .close .close .close) .close) (by decide +kernel)
theorem node1152 : Closed I LiteralKeys.keys13 state1152 :=
  Indexed.check _ (.split 2147477503 (.split 2147483647 .close .close (.split 2164293631 .close .close .close)) (.invalid false) (.split 2147483647 (.split 2164293631 .close .close .close) (.split 2164293631 .close .close (.split 4328587261 (.split 4311744511 .close .close .close) (.invalid false) .close)) (.split 2164293631 .close (.split 4311744511 .close .close .close) .close))) (by decide +kernel)
theorem node1183 : Closed I LiteralKeys.keys13 state1183 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1184 : Closed I LiteralKeys.keys13 state1184 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1187 : Closed I LiteralKeys.keys13 state1187 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1188 : Closed I LiteralKeys.keys13 state1188 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1190 : Closed I LiteralKeys.keys13 state1190 :=
  Indexed.check _ (.split 2164293631 .close (.split 2147483647 .close .close (.split 4311744511 .close .close .close)) .close) (by decide +kernel)
end K19Middle.Frozen13.Short0
