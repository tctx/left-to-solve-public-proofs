import K19Short13R0States
namespace K19Middle.Frozen13.Short0
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node537 : Closed I LiteralKeys.keys13 state537 :=
  Indexed.check _ .close (by decide +kernel)
theorem node538 : Closed I LiteralKeys.keys13 state538 :=
  Indexed.check _ .close (by decide +kernel)
theorem node539 : Closed I LiteralKeys.keys13 state539 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node542 : Closed I LiteralKeys.keys13 state542 :=
  Indexed.check _ (.split 263167 .close .close (.split 524287 .close .close (.split 528391 .close .close (.split 1048447 .close (.invalid false) (.split 1048573 .close (.invalid false) (.split 2096893 .close (.invalid false) (.split 2113567 .close .close (.split 4194271 (.split 16842751 .close .close .close) (.invalid false) .close)))))))) (by decide +kernel)
theorem node570 : Closed I LiteralKeys.keys13 state570 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node573 : Closed I LiteralKeys.keys13 state573 :=
  Indexed.check _ .close (by decide +kernel)
theorem node574 : Closed I LiteralKeys.keys13 state574 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node576 : Closed I LiteralKeys.keys13 state576 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short0
