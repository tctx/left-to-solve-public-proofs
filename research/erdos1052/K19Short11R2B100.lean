import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node7820 : Closed I LiteralKeys.keys11 state7820 :=
  Indexed.check _ .close (by decide +kernel)
theorem node7821 : Closed I LiteralKeys.keys11 state7821 :=
  Indexed.check _ (.split 528391 (.split 1048573 (.split 2113567 .close (.split 16842751 .close .close .close) .close) (.split 2113567 (.split 2499967 .close .close (.invalid true)) .close .close) (.invalid true)) .close .close) (by decide +kernel)
theorem node7840 : Closed I LiteralKeys.keys11 state7840 :=
  Indexed.check _ (.split 528391 (.split 1048573 (.split 4194271 .close (.invalid false) .close) (.invalid false) (.split 2113567 (.split 2499967 .close .close (.invalid true)) .close .close)) .close .close) (by decide +kernel)
theorem node7856 : Closed I LiteralKeys.keys11 state7856 :=
  Indexed.check _ (.split 263167 (.split 524287 (.split 528391 .close .close .close) .close .close) .close .close) (by decide +kernel)
theorem node7866 : Closed I LiteralKeys.keys11 state7866 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node7867 : Closed I LiteralKeys.keys11 state7867 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node7868 : Closed I LiteralKeys.keys11 state7868 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node7869 : Closed I LiteralKeys.keys11 state7869 :=
  Indexed.check _ (.split 16447 (.split 19531 (.split 131071 .close (.split 263071 .close .close (.invalid true)) (.split 263071 .close .close (.invalid true))) .close (.invalid true)) .close .close) (by decide +kernel)
end K19Middle.Frozen11.Short2
