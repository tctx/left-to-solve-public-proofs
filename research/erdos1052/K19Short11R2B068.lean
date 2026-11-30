import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node5194 : Closed I LiteralKeys.keys11 state5194 :=
  Indexed.check _ (.split 528391 .close .close .close) (by decide +kernel)
theorem node5198 : Closed I LiteralKeys.keys11 state5198 :=
  Indexed.check _ (.split 528391 .close .close (.split 2029567 (.split 2113567 .close .close (.split 4074991 .close (.invalid false) .close)) (.invalid false) (.split 2113567 .close .close .close))) (by decide +kernel)
theorem node5214 : Closed I LiteralKeys.keys11 state5214 :=
  Indexed.check _ (.split 528391 .close (.split 1048573 (.split 2029567 (.split 2113567 .close .close (.split 4074991 .close (.invalid false) .close)) (.invalid false) (.split 2113567 .close .close .close)) (.invalid false) .close) (.split 2499967 (.split 2113567 .close .close .close) .close (.invalid true))) (by decide +kernel)
theorem node5240 : Closed I LiteralKeys.keys11 state5240 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close .close (.split 2113567 .close .close .close)) (.split 528391 .close .close (.split 2029567 .close (.invalid false) .close))) (by decide +kernel)
theorem node5256 : Closed I LiteralKeys.keys11 state5256 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node5258 : Closed I LiteralKeys.keys11 state5258 :=
  Indexed.check _ .close (by decide +kernel)
theorem node5259 : Closed I LiteralKeys.keys11 state5259 :=
  Indexed.check _ (.split 528391 (.split 2113567 .close .close .close) (.split 1048573 (.split 2029567 .close (.invalid false) (.split 2113567 .close .close (.split 2499967 (.split 16842751 .close .close .close) .close (.invalid true)))) .close (.invalid true)) .close) (by decide +kernel)
theorem node5281 : Closed I LiteralKeys.keys11 state5281 :=
  Indexed.check _ (.split 528391 (.split 2029567 .close (.invalid false) .close) .close (.split 2113567 .close (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) .close)) (by decide +kernel)
end K19Middle.Frozen11.Short2
