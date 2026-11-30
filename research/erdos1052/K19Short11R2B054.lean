import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node4225 : Closed I LiteralKeys.keys11 state4225 :=
  Indexed.check _ (.split 2096893 (.split 2113567 .close .close (.split 4194271 .close (.invalid false) .close)) (.invalid false) (.split 2113567 (.split 4194271 .close (.invalid false) .close) (.split 2499967 .close .close (.invalid true)) .close)) (by decide +kernel)
theorem node4245 : Closed I LiteralKeys.keys11 state4245 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4246 : Closed I LiteralKeys.keys11 state4246 :=
  Indexed.check _ (.split 528391 .close .close .close) (by decide +kernel)
theorem node4250 : Closed I LiteralKeys.keys11 state4250 :=
  Indexed.check _ (.split 528391 .close (.split 1048447 .close (.invalid false) (.split 1048573 .close (.invalid false) (.split 2029567 .close (.invalid false) (.split 2096893 .close (.invalid false) (.split 2113567 .close .close (.split 2499967 (.split 4194271 .close (.invalid false) (.split 16842751 (.split 29326783 .close .close (.invalid true)) .close .close)) .close (.invalid true))))))) .close) (by decide +kernel)
theorem node4281 : Closed I LiteralKeys.keys11 state4281 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node4284 : Closed I LiteralKeys.keys11 state4284 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close .close .close) (.split 528391 .close .close .close)) (by decide +kernel)
theorem node4294 : Closed I LiteralKeys.keys11 state4294 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node4296 : Closed I LiteralKeys.keys11 state4296 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen11.Short2
