import K19Short13R0States
namespace K19Middle.Frozen13.Short0
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node253 : Closed I LiteralKeys.keys13 state253 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node255 : Closed I LiteralKeys.keys13 state255 :=
  Indexed.check _ (.split 528391 .close .close .close) (by decide +kernel)
theorem node259 : Closed I LiteralKeys.keys13 state259 :=
  Indexed.check _ (.split 528391 .close .close (.split 1048573 (.split 2029567 (.split 2113567 .close (.split 16842751 .close .close .close) .close) (.split 2113567 (.split 16842751 .close .close .close) (.split 2499967 .close .close (.invalid true)) .close) (.invalid true)) (.split 2113567 (.split 16842751 .close .close .close) .close .close) (.invalid true))) (by decide +kernel)
theorem node290 : Closed I LiteralKeys.keys13 state290 :=
  Indexed.check _ (.split 528391 .close (.split 1048573 (.split 2029567 (.split 2113567 .close (.split 16777183 (.split 16842751 .close .close .close) (.invalid false) .close) .close) (.split 2113567 (.split 16777183 (.split 16842751 .close .close .close) (.invalid false) .close) (.split 2499967 .close .close (.invalid true)) .close) (.invalid true)) (.invalid false) .close) .close) (by decide +kernel)
theorem node321 : Closed I LiteralKeys.keys13 state321 :=
  Indexed.check _ .close (by decide +kernel)
theorem node322 : Closed I LiteralKeys.keys13 state322 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node326 : Closed I LiteralKeys.keys13 state326 :=
  Indexed.check _ .close (by decide +kernel)
theorem node327 : Closed I LiteralKeys.keys13 state327 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short0
