import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1049 : Closed I LiteralKeys.keys13 state1049 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1050 : Closed I LiteralKeys.keys13 state1050 :=
  Indexed.check _ (.split 2113567 (.split 4074991 (.split 16842751 .close .close (.split 29212543 .close (.invalid false) .close)) (.invalid false) .close) (.split 2499967 (.split 4194271 .close .close (.invalid true)) .close (.invalid true)) .close) (by decide +kernel)
theorem node1069 : Closed I LiteralKeys.keys13 state1069 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1070 : Closed I LiteralKeys.keys13 state1070 :=
  Indexed.check _ (.split 2096893 (.split 2113567 (.split 2499967 .close (.split 4194271 (.split 16842751 .close .close .close) .close (.invalid true)) (.invalid true)) (.split 2499967 (.split 4194271 .close .close (.invalid true)) .close (.invalid true)) .close) (.invalid false) .close) (by decide +kernel)
theorem node1092 : Closed I LiteralKeys.keys13 state1092 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1093 : Closed I LiteralKeys.keys13 state1093 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1096 : Closed I LiteralKeys.keys13 state1096 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1099 : Closed I LiteralKeys.keys13 state1099 :=
  Indexed.check _ (.split 2113567 .close .close (.split 2499967 .close (.split 4074991 (.split 4194271 (.split 16842751 .close .close .close) .close (.invalid true)) (.invalid false) .close) (.invalid true))) (by decide +kernel)
end K19Middle.Frozen13.Short7
