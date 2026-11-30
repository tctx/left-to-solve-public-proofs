import K19Short13R15States
namespace K19Middle.Frozen13.Short15
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node2 : Closed I LiteralKeys.keys13 state2 :=
  Indexed.check _ .close (by decide +kernel)
theorem node6 : Closed I LiteralKeys.keys13 state6 :=
  Indexed.check _ .close (by decide +kernel)
theorem node7 : Closed I LiteralKeys.keys13 state7 :=
  Indexed.check _ (.split 19531 .close (.invalid false) (.split 32887 .close (.invalid false) (.split 131071 .close .close (.split 228223 (.split 262111 (.split 263167 .close .close (.split 524287 .close .close (.split 528391 .close .close (.split 1048447 .close .close (.invalid true))))) .close (.invalid true)) (.invalid false) (.split 262111 (.split 263167 (.split 524287 .close .close (.split 528391 .close .close (.split 1048447 .close .close (.invalid true)))) .close (.split 1048447 (.split 524287 (.split 528391 .close .close .close) .close (.split 528391 .close .close .close)) .close (.invalid true))) .close (.invalid true)))))) (by decide +kernel)
theorem node63 : Closed I LiteralKeys.keys13 state63 :=
  Indexed.check _ .close (by decide +kernel)
theorem node64 : Closed I LiteralKeys.keys13 state64 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node66 : Closed I LiteralKeys.keys13 state66 :=
  Indexed.check _ .close (by decide +kernel)
theorem node67 : Closed I LiteralKeys.keys13 state67 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node69 : Closed I LiteralKeys.keys13 state69 :=
  Indexed.check _ (.split 228223 (.split 262111 .close (.split 263167 .close (.split 524287 .close .close .close) .close) (.invalid true)) (.invalid false) (.split 262111 .close (.split 263167 .close (.split 524287 .close (.split 528391 .close .close (.split 524221 .close (.split 1048573 .close .close (.invalid true)) (.invalid true))) .close) .close) (.invalid true))) (by decide +kernel)
end K19Middle.Frozen13.Short15
