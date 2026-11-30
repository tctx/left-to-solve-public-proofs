import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node260 : Closed I LiteralKeys.keys11 state260 :=
  Indexed.check _ (.split 1048447 .close (.split 1048573 (.split 2029567 .close (.invalid false) .close) (.invalid false) (.split 2029567 (.split 2113567 .close .close (.split 4074991 .close (.invalid false) .close)) (.invalid false) (.split 2113567 .close .close .close))) (.invalid true)) (by decide +kernel)
theorem node282 : Closed I LiteralKeys.keys11 state282 :=
  Indexed.check _ (.split 1048447 .close (.split 1048573 .close (.invalid false) (.split 2029567 .close (.invalid false) (.split 2113567 .close .close (.split 16842751 .close .close .close)))) (.invalid true)) (by decide +kernel)
theorem node300 : Closed I LiteralKeys.keys11 state300 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close .close .close) (.split 528391 .close .close .close)) (by decide +kernel)
theorem node311 : Closed I LiteralKeys.keys11 state311 :=
  Indexed.check _ .close (by decide +kernel)
theorem node312 : Closed I LiteralKeys.keys11 state312 :=
  Indexed.check _ (.split 528391 .close .close (.split 2029567 (.split 4074991 (.split 2113567 .close .close .close) (.invalid false) .close) (.invalid false) .close)) (by decide +kernel)
theorem node325 : Closed I LiteralKeys.keys11 state325 :=
  Indexed.check _ (.split 528391 .close .close (.split 1048573 (.split 2029567 (.split 2113567 .close .close (.split 2499967 .close (.split 4194271 .close .close (.invalid true)) (.invalid true))) (.invalid false) (.split 2113567 .close (.split 16777183 (.split 16842751 .close .close .close) (.invalid false) .close) .close)) (.invalid false) .close)) (by decide +kernel)
theorem node353 : Closed I LiteralKeys.keys11 state353 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node354 : Closed I LiteralKeys.keys11 state354 :=
  Indexed.check _ (.split 524221 (.split 524287 (.split 528391 .close .close .close) .close (.split 528391 .close .close .close)) .close (.invalid true)) (by decide +kernel)
end K19Middle.Frozen11.Short2
