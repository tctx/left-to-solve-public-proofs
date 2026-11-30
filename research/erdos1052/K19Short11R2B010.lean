import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node849 : Closed I LiteralKeys.keys11 state849 :=
  Indexed.check _ .close (by decide +kernel)
theorem node850 : Closed I LiteralKeys.keys11 state850 :=
  Indexed.check _ (.split 528391 .close .close (.split 1048573 .close (.split 2113567 .close (.split 2499967 .close .close (.invalid true)) .close) (.invalid true))) (by decide +kernel)
theorem node864 : Closed I LiteralKeys.keys11 state864 :=
  Indexed.check _ (.split 2029567 .close (.invalid false) .close) (by decide +kernel)
theorem node868 : Closed I LiteralKeys.keys11 state868 :=
  Indexed.check _ .close (by decide +kernel)
theorem node869 : Closed I LiteralKeys.keys11 state869 :=
  Indexed.check _ (.split 1048573 (.split 2029567 (.split 2113567 .close (.split 2499967 .close (.split 16842751 .close .close .close) (.invalid true)) .close) (.invalid false) (.split 2113567 .close (.split 2499967 .close (.split 4999933 (.split 16842751 .close .close (.split 29326783 .close .close (.invalid true))) (.split 16842751 .close .close .close) (.invalid true)) (.invalid true)) .close)) (.invalid false) .close) (by decide +kernel)
theorem node903 : Closed I LiteralKeys.keys11 state903 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node904 : Closed I LiteralKeys.keys11 state904 :=
  Indexed.check _ (.split 524221 (.split 524287 (.split 528391 .close .close .close) .close (.split 528391 .close .close .close)) .close (.invalid true)) (by decide +kernel)
theorem node919 : Closed I LiteralKeys.keys11 state919 :=
  Indexed.check _ (.split 528391 .close (.split 2113567 .close (.split 2029567 .close (.invalid false) (.split 4194271 .close (.invalid false) .close)) .close) (.split 2029567 .close (.invalid false) .close)) (by decide +kernel)
end K19Middle.Frozen11.Short2
