import K19Index11
import K19Coeff11R8States
namespace K19Middle.Frozen11.Coeff8
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node2486 : Closed I LiteralKeys.keys11 state2486 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2487 : Closed I LiteralKeys.keys11 state2487 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2488 : Closed I LiteralKeys.keys11 state2488 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node2490 : Closed I LiteralKeys.keys11 state2490 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2491 : Closed I LiteralKeys.keys11 state2491 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node2493 : Closed I LiteralKeys.keys11 state2493 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2496 : Closed I LiteralKeys.keys11 state2496 :=
  Indexed.check _ (.split 262111 (.split 263167 .close .close .close) (.split 263167 .close (.split 524221 .close (.split 524287 .close .close .close) (.invalid true)) (.split 524221 (.split 524287 .close .close .close) (.split 524287 .close .close .close) (.invalid true))) (.invalid true)) (by decide +kernel)
theorem node2522 : Closed I LiteralKeys.keys11 state2522 :=
  Indexed.check _ (.split 263167 .close (.split 524287 .close .close .close) (.split 524287 .close .close .close)) (by decide +kernel)
end K19Middle.Frozen11.Coeff8
