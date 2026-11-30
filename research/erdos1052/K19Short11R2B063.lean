import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node4919 : Closed I LiteralKeys.keys11 state4919 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node4920 : Closed I LiteralKeys.keys11 state4920 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4921 : Closed I LiteralKeys.keys11 state4921 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4922 : Closed I LiteralKeys.keys11 state4922 :=
  Indexed.check _ .close (by decide +kernel)
theorem node4925 : Closed I LiteralKeys.keys11 state4925 :=
  Indexed.check _ (.split 1048573 (.split 2113567 (.split 2029567 .close (.invalid false) .close) .close (.split 2499967 (.split 16842751 .close .close .close) .close (.invalid true))) (.invalid false) (.split 2113567 (.split 2499967 (.split 16842751 .close .close .close) .close (.invalid true)) .close .close)) (by decide +kernel)
theorem node4950 : Closed I LiteralKeys.keys11 state4950 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node4951 : Closed I LiteralKeys.keys11 state4951 :=
  Indexed.check _ (.split 1048573 (.split 2029567 (.split 2113567 (.split 2499967 (.split 16842751 .close .close .close) .close (.invalid true)) .close .close) (.invalid false) .close) (.invalid false) .close) (by decide +kernel)
theorem node4967 : Closed I LiteralKeys.keys11 state4967 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen11.Short2
