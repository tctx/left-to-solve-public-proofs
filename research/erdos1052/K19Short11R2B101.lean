import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node7885 : Closed I LiteralKeys.keys11 state7885 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node7892 : Closed I LiteralKeys.keys11 state7892 :=
  Indexed.check _ (.split 262111 .close .close (.invalid true)) (by decide +kernel)
theorem node7897 : Closed I LiteralKeys.keys11 state7897 :=
  Indexed.check _ (.split 263167 .close .close .close) (by decide +kernel)
theorem node7901 : Closed I LiteralKeys.keys11 state7901 :=
  Indexed.check _ (.split 228223 (.split 262111 .close (.split 263167 .close .close .close) (.invalid true)) (.split 262111 (.split 263167 .close .close .close) (.split 263167 (.split 524287 .close .close .close) (.split 524287 .close .close (.split 528391 .close .close .close)) (.split 524287 .close (.split 528391 .close .close .close) .close)) (.invalid true)) (.invalid true)) (by decide +kernel)
theorem node7935 : Closed I LiteralKeys.keys11 state7935 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node7936 : Closed I LiteralKeys.keys11 state7936 :=
  Indexed.check _ (.split 156217 .close (.split 262111 .close (.split 263167 .close (.split 524287 .close .close (.split 528391 .close .close .close)) .close) (.invalid true)) (.invalid true)) (by decide +kernel)
theorem node7956 : Closed I LiteralKeys.keys11 state7956 :=
  Indexed.check _ (.split 524287 (.split 2509861 .close .close (.invalid true)) (.split 528391 (.split 2113567 .close .close .close) (.split 2113567 .close .close .close) .close) (.split 528391 (.split 1048447 .close (.split 1048573 .close (.invalid false) (.split 2113567 (.split 16842751 .close .close .close) (.split 16842751 .close .close .close) .close)) (.invalid true)) .close .close)) (by decide +kernel)
theorem node7990 : Closed I LiteralKeys.keys11 state7990 :=
  Indexed.check _ (.split 524287 (.split 528391 (.split 2113567 .close .close .close) .close .close) .close .close) (by decide +kernel)
end K19Middle.Frozen11.Short2
