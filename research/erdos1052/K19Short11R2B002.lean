import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node134 : Closed I LiteralKeys.keys11 state134 :=
  Indexed.check _ (.split 524287 .close .close (.split 528391 .close .close (.split 2113567 .close .close .close))) (by decide +kernel)
theorem node145 : Closed I LiteralKeys.keys11 state145 :=
  Indexed.check _ .close (by decide +kernel)
theorem node146 : Closed I LiteralKeys.keys11 state146 :=
  Indexed.check _ (.split 528391 .close (.split 1048573 (.split 2029567 (.split 2113567 .close .close (.split 4074991 (.split 16842751 .close .close .close) (.invalid false) (.split 16842751 .close .close .close))) (.invalid false) (.split 2113567 (.split 16842751 .close .close .close) (.split 2499967 .close .close (.invalid true)) .close)) .close (.invalid true)) .close) (by decide +kernel)
theorem node177 : Closed I LiteralKeys.keys11 state177 :=
  Indexed.check _ (.split 528391 .close .close .close) (by decide +kernel)
theorem node181 : Closed I LiteralKeys.keys11 state181 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node182 : Closed I LiteralKeys.keys11 state182 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node183 : Closed I LiteralKeys.keys11 state183 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node187 : Closed I LiteralKeys.keys11 state187 :=
  Indexed.check _ (.split 524287 .close .close .close) (by decide +kernel)
end K19Middle.Frozen11.Short2
