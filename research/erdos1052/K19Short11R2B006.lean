import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node475 : Closed I LiteralKeys.keys11 state475 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node476 : Closed I LiteralKeys.keys11 state476 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node480 : Closed I LiteralKeys.keys11 state480 :=
  Indexed.check _ .close (by decide +kernel)
theorem node481 : Closed I LiteralKeys.keys11 state481 :=
  Indexed.check _ (.split 528391 .close .close (.split 1048447 .close (.split 2029567 (.split 4074991 (.split 2113567 .close .close .close) (.invalid false) .close) (.invalid false) .close) (.invalid true))) (by decide +kernel)
theorem node497 : Closed I LiteralKeys.keys11 state497 :=
  Indexed.check _ (.split 528391 .close .close (.split 1048447 .close (.split 1048573 (.split 2029567 (.split 2113567 .close .close (.split 4074991 .close (.invalid false) (.split 16777183 (.split 16842751 .close .close .close) (.invalid false) .close))) (.invalid false) (.split 2113567 .close (.split 16777183 (.split 16842751 .close .close .close) (.invalid false) .close) .close)) (.invalid false) .close) (.invalid true))) (by decide +kernel)
theorem node531 : Closed I LiteralKeys.keys11 state531 :=
  Indexed.check _ (.split 524287 (.split 528391 .close .close (.split 2029567 (.split 4074991 (.split 2113567 .close .close .close) (.invalid false) .close) (.invalid false) .close)) .close (.split 528391 (.split 1048573 (.split 2029567 (.split 4074991 (.split 2113567 .close .close .close) (.invalid false) .close) (.invalid false) .close) (.invalid false) .close) .close .close)) (by decide +kernel)
theorem node564 : Closed I LiteralKeys.keys11 state564 :=
  Indexed.check _ (.split 1048447 .close (.split 2029567 (.split 2113567 .close .close (.split 4074991 .close (.invalid false) (.split 16842751 .close .close .close))) (.invalid false) (.split 2113567 .close (.split 16842751 .close .close .close) .close)) (.invalid true)) (by decide +kernel)
theorem node586 : Closed I LiteralKeys.keys11 state586 :=
  Indexed.check _ (.split 1048447 (.split 2029567 (.split 2113567 .close .close (.split 4074991 (.split 16842751 .close .close .close) (.invalid false) (.split 16842751 .close .close .close))) (.invalid false) (.split 2113567 (.split 16842751 .close .close .close) (.split 16842751 .close .close .close) .close)) .close (.invalid true)) (by decide +kernel)
end K19Middle.Frozen11.Short2
