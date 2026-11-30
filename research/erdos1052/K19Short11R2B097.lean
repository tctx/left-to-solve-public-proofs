import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node7570 : Closed I LiteralKeys.keys11 state7570 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node7573 : Closed I LiteralKeys.keys11 state7573 :=
  Indexed.check _ (.split 524287 .close .close (.split 528391 .close .close .close)) (by decide +kernel)
theorem node7581 : Closed I LiteralKeys.keys11 state7581 :=
  Indexed.check _ .close (by decide +kernel)
theorem node7582 : Closed I LiteralKeys.keys11 state7582 :=
  Indexed.check _ (.split 528391 (.split 1048573 (.split 2113567 .close (.split 4194271 .close (.invalid false) (.split 16842751 .close .close .close)) .close) (.split 2113567 (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) (.split 4194271 (.split 16842751 .close .close .close) (.invalid false) .close) .close) (.invalid true)) .close .close) (by decide +kernel)
theorem node7613 : Closed I LiteralKeys.keys11 state7613 :=
  Indexed.check _ (.split 528391 (.split 1048573 (.split 2113567 .close .close (.split 2499967 .close (.split 16842751 .close .close (.split 29326783 .close .close (.invalid true))) (.invalid true))) (.invalid false) (.split 2113567 (.split 2499967 .close .close (.invalid true)) .close .close)) .close .close) (by decide +kernel)
theorem node7638 : Closed I LiteralKeys.keys11 state7638 :=
  Indexed.check _ (.split 524287 (.split 528391 .close .close .close) (.split 528391 .close .close .close) .close) (by decide +kernel)
theorem node7650 : Closed I LiteralKeys.keys11 state7650 :=
  Indexed.check _ (.split 528391 .close (.split 2113567 (.split 4194271 .close (.invalid false) (.split 16842751 .close .close .close)) (.split 2499967 .close (.split 4194271 (.split 16842751 .close .close .close) (.invalid false) .close) (.invalid true)) .close) .close) (by decide +kernel)
theorem node7672 : Closed I LiteralKeys.keys11 state7672 :=
  Indexed.check _ (.split 528391 (.split 1048573 (.split 2113567 (.split 4194271 .close (.invalid false) (.split 16842751 .close .close .close)) (.split 4194271 (.split 16842751 .close .close .close) (.invalid false) (.split 16842751 .close .close .close)) .close) .close (.invalid true)) .close .close) (by decide +kernel)
end K19Middle.Frozen11.Short2
