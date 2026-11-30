import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node6928 : Closed I LiteralKeys.keys11 state6928 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node6929 : Closed I LiteralKeys.keys11 state6929 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node6930 : Closed I LiteralKeys.keys11 state6930 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node6933 : Closed I LiteralKeys.keys11 state6933 :=
  Indexed.check _ (.split 131071 .close .close .close) (by decide +kernel)
theorem node6940 : Closed I LiteralKeys.keys11 state6940 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close .close .close) .close) (by decide +kernel)
theorem node6948 : Closed I LiteralKeys.keys11 state6948 :=
  Indexed.check _ (.split 528391 .close .close .close) (by decide +kernel)
theorem node6953 : Closed I LiteralKeys.keys11 state6953 :=
  Indexed.check _ .close (by decide +kernel)
theorem node6954 : Closed I LiteralKeys.keys11 state6954 :=
  Indexed.check _ (.split 1048573 (.split 2499943 (.split 2509861 .close .close (.invalid true)) .close (.invalid true)) (.split 2029567 (.split 2113567 (.split 2499943 (.split 2509861 (.split 4998823 (.split 16842751 .close .close .close) .close (.invalid true)) .close (.invalid true)) .close (.invalid true)) .close .close) (.invalid false) .close) (.invalid true)) (by decide +kernel)
end K19Middle.Frozen11.Short2
