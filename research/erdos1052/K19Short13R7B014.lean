import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node627 : Closed I LiteralKeys.keys13 state627 :=
  Indexed.check _ .close (by decide +kernel)
theorem node628 : Closed I LiteralKeys.keys13 state628 :=
  Indexed.check _ (.split 524287 (.split 528391 (.split 2029567 .close (.invalid false) (.split 2113567 .close .close .close)) (.split 2029567 .close (.invalid false) (.split 2113567 .close .close .close)) .close) (.split 528391 (.split 2029567 .close (.invalid false) (.split 2113567 .close .close .close)) .close .close) .close) (by decide +kernel)
theorem node656 : Closed I LiteralKeys.keys13 state656 :=
  Indexed.check _ .close (by decide +kernel)
theorem node657 : Closed I LiteralKeys.keys13 state657 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node660 : Closed I LiteralKeys.keys13 state660 :=
  Indexed.check _ (.split 263167 .close (.split 524287 .close (.split 528391 .close (.split 2029567 .close (.invalid false) .close) .close) .close) .close) (by decide +kernel)
theorem node674 : Closed I LiteralKeys.keys13 state674 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close (.split 2029567 .close (.invalid false) .close) .close) .close) (by decide +kernel)
theorem node684 : Closed I LiteralKeys.keys13 state684 :=
  Indexed.check _ (.split 524221 (.split 524287 (.split 528391 .close (.split 2029567 .close (.invalid false) .close) .close) (.split 528391 (.split 2029567 .close (.invalid false) .close) .close .close) .close) (.split 524287 (.split 528391 (.split 2029567 .close (.invalid false) .close) .close .close) .close .close) (.invalid true)) (by decide +kernel)
theorem node712 : Closed I LiteralKeys.keys13 state712 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short7
