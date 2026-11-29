import K19Index11
import K19Coeff11R8States
namespace K19Middle.Frozen11.Coeff8
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node8128 : Closed I LiteralKeys.keys11 state8128 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node8132 : Closed I LiteralKeys.keys11 state8132 :=
  Indexed.check _ (.split 524287 .close .close .close) (by decide +kernel)
theorem node8136 : Closed I LiteralKeys.keys11 state8136 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close .close (.split 1048447 .close (.invalid false) (.split 1048573 .close (.split 2029567 .close (.split 2096893 (.split 2113567 .close .close .close) (.invalid false) (.split 2113567 .close .close .close)) (.invalid true)) (.invalid true)))) (.split 528391 .close .close (.split 1048447 (.split 1048573 .close (.invalid false) .close) (.invalid false) (.split 1048573 (.split 2029567 .close .close (.invalid true)) (.invalid false) (.split 2029567 .close .close (.invalid true)))))) (by decide +kernel)
theorem node8179 : Closed I LiteralKeys.keys11 state8179 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close (.split 1048447 .close (.invalid false) (.split 1048573 (.split 2029567 .close .close (.invalid true)) (.split 2029567 (.split 2096893 .close (.invalid false) (.split 2113567 .close .close (.split 2499967 .close (.invalid false) (.split 4074991 .close (.split 4194271 (.split 4999933 .close (.invalid false) .close) (.invalid false) .close) (.invalid true))))) .close (.invalid true)) (.invalid true))) .close) (.split 528391 .close (.split 1048447 .close (.invalid false) (.split 1048573 .close (.invalid false) (.split 2029567 (.split 2096893 (.split 2113567 .close .close .close) (.invalid false) (.split 2113567 .close .close (.split 2499967 .close (.invalid false) (.split 4074991 .close .close (.invalid true))))) .close (.invalid true)))) .close)) (by decide +kernel)
theorem node8243 : Closed I LiteralKeys.keys11 state8243 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node8246 : Closed I LiteralKeys.keys11 state8246 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close .close .close) (.split 528391 .close .close .close)) (by decide +kernel)
theorem node8256 : Closed I LiteralKeys.keys11 state8256 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node8258 : Closed I LiteralKeys.keys11 state8258 :=
  Indexed.check _ (.split 528391 .close .close .close) (by decide +kernel)
end K19Middle.Frozen11.Coeff8
