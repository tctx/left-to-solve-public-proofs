import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node997 : Closed I LiteralKeys.keys13 state997 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node998 : Closed I LiteralKeys.keys13 state998 :=
  Indexed.check _ (.split 2113567 .close (.split 2499967 .close (.split 4194271 .close (.invalid false) (.split 4999933 (.split 16777183 .close (.split 16842751 .close (.split 29326783 (.split 134742007 .close .close (.invalid true)) .close (.invalid true)) .close) (.invalid true)) .close (.invalid true))) (.invalid true)) (.split 4194271 (.split 16842751 .close .close .close) (.invalid false) .close)) (by decide +kernel)
theorem node1030 : Closed I LiteralKeys.keys13 state1030 :=
  Indexed.check _ (.split 2113567 .close .close (.split 2499967 (.split 4074991 (.split 4194271 .close (.invalid false) (.split 16842751 .close .close .close)) (.invalid false) (.split 4194271 (.split 16842751 .close .close .close) (.invalid false) .close)) .close (.invalid true))) (by decide +kernel)
theorem node1052 : Closed I LiteralKeys.keys13 state1052 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1053 : Closed I LiteralKeys.keys13 state1053 :=
  Indexed.check _ (.split 2113567 (.split 2499967 (.split 4194271 .close (.invalid false) (.split 16842751 (.split 29326783 .close (.split 80311471 .close .close (.invalid true)) (.invalid true)) .close .close)) .close (.invalid true)) .close .close) (by decide +kernel)
theorem node1072 : Closed I LiteralKeys.keys13 state1072 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1073 : Closed I LiteralKeys.keys13 state1073 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1074 : Closed I LiteralKeys.keys13 state1074 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short2
