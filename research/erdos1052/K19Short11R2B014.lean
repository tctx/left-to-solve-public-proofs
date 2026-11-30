import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1162 : Closed I LiteralKeys.keys11 state1162 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1165 : Closed I LiteralKeys.keys11 state1165 :=
  Indexed.check _ (.split 2113567 .close (.split 2029567 .close (.invalid false) (.split 4194271 .close (.invalid false) .close)) .close) (by decide +kernel)
theorem node1175 : Closed I LiteralKeys.keys11 state1175 :=
  Indexed.check _ (.split 1048447 (.split 2029567 (.split 2113567 .close .close (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true))) (.invalid false) (.split 2113567 (.split 4194271 .close (.invalid false) .close) (.split 4194271 .close (.invalid false) .close) .close)) .close (.invalid true)) (by decide +kernel)
theorem node1200 : Closed I LiteralKeys.keys11 state1200 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1201 : Closed I LiteralKeys.keys11 state1201 :=
  Indexed.check _ (.split 528391 (.split 1048447 (.split 1048573 (.split 2029567 (.split 2113567 .close .close (.split 2499967 .close (.split 4074991 (.split 4194271 .close (.invalid false) .close) (.invalid false) .close) (.invalid true))) (.invalid false) (.split 2113567 (.split 4194271 .close (.invalid false) .close) (.split 4194271 .close (.invalid false) .close) .close)) .close (.invalid true)) .close (.invalid true)) .close .close) (by decide +kernel)
theorem node1235 : Closed I LiteralKeys.keys11 state1235 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1239 : Closed I LiteralKeys.keys11 state1239 :=
  Indexed.check _ (.split 528391 .close .close (.split 2029567 (.split 2113567 .close (.split 4074991 (.split 4194271 (.split 16842751 .close .close .close) (.invalid false) .close) (.invalid false) .close) .close) (.invalid false) .close)) (by decide +kernel)
theorem node1258 : Closed I LiteralKeys.keys11 state1258 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen11.Short2
