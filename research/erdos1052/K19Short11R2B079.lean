import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node6014 : Closed I LiteralKeys.keys11 state6014 :=
  Indexed.check _ .close (by decide +kernel)
theorem node6015 : Closed I LiteralKeys.keys11 state6015 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node6017 : Closed I LiteralKeys.keys11 state6017 :=
  Indexed.check _ .close (by decide +kernel)
theorem node6019 : Closed I LiteralKeys.keys11 state6019 :=
  Indexed.check _ (.split 2096893 (.split 2113567 .close .close .close) (.invalid false) (.split 2113567 .close (.split 2499967 .close .close (.invalid true)) (.split 4074991 (.split 4194271 .close (.invalid false) .close) (.invalid false) .close))) (by decide +kernel)
theorem node6038 : Closed I LiteralKeys.keys11 state6038 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node6039 : Closed I LiteralKeys.keys11 state6039 :=
  Indexed.check _ (.split 2096893 (.split 2113567 .close .close (.split 4194271 .close (.invalid false) .close)) (.invalid false) (.split 4194271 (.split 2113567 .close .close .close) (.invalid false) .close)) (by decide +kernel)
theorem node6055 : Closed I LiteralKeys.keys11 state6055 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node6056 : Closed I LiteralKeys.keys11 state6056 :=
  Indexed.check _ (.split 1048447 .close (.invalid false) (.split 1048573 (.split 2113567 .close (.split 2029567 .close (.invalid false) .close) .close) (.split 2499967 (.split 2113567 .close .close .close) .close (.invalid true)) (.invalid true))) (by decide +kernel)
end K19Middle.Frozen11.Short2
