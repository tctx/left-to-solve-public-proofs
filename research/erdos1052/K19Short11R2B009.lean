import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node759 : Closed I LiteralKeys.keys11 state759 :=
  Indexed.check _ (.split 2029567 .close (.invalid false) .close) (by decide +kernel)
theorem node763 : Closed I LiteralKeys.keys11 state763 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node765 : Closed I LiteralKeys.keys11 state765 :=
  Indexed.check _ (.split 2096893 (.split 2113567 .close .close .close) (.split 2113567 .close (.split 2499967 .close .close (.invalid true)) (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true))) (.invalid true)) (by decide +kernel)
theorem node784 : Closed I LiteralKeys.keys11 state784 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node785 : Closed I LiteralKeys.keys11 state785 :=
  Indexed.check _ (.split 2096893 (.split 2113567 .close (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) .close) (.split 2113567 (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) (.split 2499967 (.split 4194271 .close (.invalid false) (.split 16842751 .close (.split 33554167 .close (.invalid false) .close) .close)) .close (.invalid true)) .close) (.invalid true)) (by decide +kernel)
theorem node819 : Closed I LiteralKeys.keys11 state819 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node820 : Closed I LiteralKeys.keys11 state820 :=
  Indexed.check _ (.split 1048573 .close (.invalid false) (.split 2029567 .close (.invalid false) (.split 2113567 .close .close (.split 4194271 .close (.invalid false) .close)))) (by decide +kernel)
theorem node835 : Closed I LiteralKeys.keys11 state835 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close .close .close) (.split 528391 .close (.split 2029567 .close (.invalid false) .close) .close)) (by decide +kernel)
end K19Middle.Frozen11.Short2
