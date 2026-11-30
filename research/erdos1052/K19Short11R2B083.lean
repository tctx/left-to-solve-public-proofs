import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node6315 : Closed I LiteralKeys.keys11 state6315 :=
  Indexed.check _ .close (by decide +kernel)
theorem node6316 : Closed I LiteralKeys.keys11 state6316 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node6317 : Closed I LiteralKeys.keys11 state6317 :=
  Indexed.check _ (.split 524287 (.split 528391 (.split 2029567 .close (.invalid false) (.split 2113567 .close .close (.split 4194271 .close (.invalid false) .close))) .close .close) .close .close) (by decide +kernel)
theorem node6336 : Closed I LiteralKeys.keys11 state6336 :=
  Indexed.check _ .close (by decide +kernel)
theorem node6337 : Closed I LiteralKeys.keys11 state6337 :=
  Indexed.check _ (.split 528391 (.split 2029567 .close (.invalid false) .close) (.split 2029567 .close (.invalid false) .close) (.split 1048447 (.split 2113567 .close (.split 2029567 .close (.invalid false) .close) .close) (.invalid false) (.split 1048573 .close (.split 2113567 .close (.split 2499967 .close (.split 4999933 .close (.split 16842751 .close .close .close) (.invalid true)) (.invalid true)) .close) (.invalid true)))) (by decide +kernel)
theorem node6372 : Closed I LiteralKeys.keys11 state6372 :=
  Indexed.check _ (.split 1048573 .close (.invalid false) .close) (by decide +kernel)
theorem node6376 : Closed I LiteralKeys.keys11 state6376 :=
  Indexed.check _ .close (by decide +kernel)
theorem node6377 : Closed I LiteralKeys.keys11 state6377 :=
  Indexed.check _ (.split 1048447 (.split 1048573 .close (.invalid false) (.split 2113567 .close .close .close)) (.invalid false) (.split 1048573 (.split 2113567 .close (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) .close) (.invalid false) (.split 2113567 .close (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) .close))) (by decide +kernel)
end K19Middle.Frozen11.Short2
