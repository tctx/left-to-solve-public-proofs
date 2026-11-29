import K19Index11
import K19Coeff11R8States
namespace K19Middle.Frozen11.Coeff8
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node6733 : Closed I LiteralKeys.keys11 state6733 :=
  Indexed.check _ .close (by decide +kernel)
theorem node6734 : Closed I LiteralKeys.keys11 state6734 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node6736 : Closed I LiteralKeys.keys11 state6736 :=
  Indexed.check _ .close (by decide +kernel)
theorem node6739 : Closed I LiteralKeys.keys11 state6739 :=
  Indexed.check _ (.split 262111 .close (.invalid false) (.split 263167 .close (.split 524221 .close (.invalid false) (.split 524287 .close .close .close)) (.split 524221 .close (.invalid false) (.split 524287 .close .close .close)))) (by decide +kernel)
theorem node6759 : Closed I LiteralKeys.keys11 state6759 :=
  Indexed.check _ (.split 263167 .close (.split 524287 .close .close .close) (.split 524287 .close .close .close)) (by decide +kernel)
theorem node6769 : Closed I LiteralKeys.keys11 state6769 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node6771 : Closed I LiteralKeys.keys11 state6771 :=
  Indexed.check _ (.split 524221 (.split 524287 .close .close .close) (.invalid false) (.split 524287 .close .close (.split 528391 .close .close .close))) (by decide +kernel)
theorem node6784 : Closed I LiteralKeys.keys11 state6784 :=
  Indexed.check _ (.split 524221 (.split 524287 .close (.split 528391 .close .close .close) (.split 528391 .close .close .close)) (.invalid false) (.split 524287 .close (.split 528391 .close (.split 1048573 (.split 2029567 (.split 2113567 .close (.split 2499967 .close (.invalid false) (.split 4074991 .close (.split 4999933 (.split 16777183 (.split 16842751 .close .close .close) (.split 16842751 .close .close .close) (.invalid true)) (.invalid false) .close) (.invalid true))) .close) (.split 2113567 .close .close .close) (.invalid true)) .close (.invalid true)) .close) (.split 528391 .close .close .close))) (by decide +kernel)
end K19Middle.Frozen11.Coeff8
