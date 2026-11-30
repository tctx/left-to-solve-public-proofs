import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1115 : Closed I LiteralKeys.keys13 state1115 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1116 : Closed I LiteralKeys.keys13 state1116 :=
  Indexed.check _ (.split 2113567 (.split 2499967 .close (.split 4194271 (.split 16842751 .close .close .close) .close (.invalid true)) (.invalid true)) (.split 2499967 (.split 4194271 .close .close (.invalid true)) .close (.invalid true)) .close) (by decide +kernel)
theorem node1135 : Closed I LiteralKeys.keys13 state1135 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1136 : Closed I LiteralKeys.keys13 state1136 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1137 : Closed I LiteralKeys.keys13 state1137 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1142 : Closed I LiteralKeys.keys13 state1142 :=
  Indexed.check _ (.split 2113567 .close .close (.split 2499967 .close (.split 4074991 (.split 4194271 (.split 4999933 .close (.split 16777183 (.split 16842751 .close .close (.split 67108351 .close .close (.invalid true))) .close (.invalid true)) (.invalid true)) .close (.invalid true)) (.invalid false) .close) (.invalid true))) (by decide +kernel)
theorem node1167 : Closed I LiteralKeys.keys13 state1167 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1168 : Closed I LiteralKeys.keys13 state1168 :=
  Indexed.check _ (.split 2113567 (.split 2499967 .close (.split 4194271 (.split 4999933 .close (.split 16777183 (.split 16842751 .close .close (.split 67108351 .close .close (.invalid true))) .close (.invalid true)) (.invalid true)) .close (.invalid true)) (.invalid true)) (.split 2499967 (.split 4194271 (.split 16842751 .close .close .close) .close (.invalid true)) .close (.invalid true)) .close) (by decide +kernel)
end K19Middle.Frozen13.Short7
