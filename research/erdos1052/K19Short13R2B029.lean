import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1157 : Closed I LiteralKeys.keys13 state1157 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1158 : Closed I LiteralKeys.keys13 state1158 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1159 : Closed I LiteralKeys.keys13 state1159 :=
  Indexed.check _ (.split 4194271 (.split 16842751 .close .close .close) (.invalid false) .close) (by decide +kernel)
theorem node1167 : Closed I LiteralKeys.keys13 state1167 :=
  Indexed.check _ (.split 2113567 .close .close (.split 2499967 (.split 4074991 (.split 4194271 .close (.invalid false) (.split 16842751 .close .close .close)) (.invalid false) (.split 4194271 (.split 16842751 .close .close .close) (.invalid false) .close)) .close (.invalid true))) (by decide +kernel)
theorem node1189 : Closed I LiteralKeys.keys13 state1189 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1190 : Closed I LiteralKeys.keys13 state1190 :=
  Indexed.check _ (.split 2113567 (.split 2499967 (.split 4194271 .close (.invalid false) (.split 16842751 (.split 29326783 .close (.split 80311471 .close .close (.invalid true)) (.invalid true)) .close .close)) .close (.invalid true)) .close .close) (by decide +kernel)
theorem node1209 : Closed I LiteralKeys.keys13 state1209 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1210 : Closed I LiteralKeys.keys13 state1210 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short2
