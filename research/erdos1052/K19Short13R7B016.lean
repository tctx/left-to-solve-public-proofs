import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node731 : Closed I LiteralKeys.keys13 state731 :=
  Indexed.check _ .close (by decide +kernel)
theorem node733 : Closed I LiteralKeys.keys13 state733 :=
  Indexed.check _ (.split 263167 (.split 524287 .close .close .close) (.split 524287 .close .close (.split 528391 .close .close .close)) (.split 524287 .close (.split 528391 .close (.split 2029567 .close (.invalid false) .close) .close) .close)) (by decide +kernel)
theorem node755 : Closed I LiteralKeys.keys13 state755 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node756 : Closed I LiteralKeys.keys13 state756 :=
  Indexed.check _ (.split 263167 (.split 524287 .close (.split 528391 .close (.split 2113567 .close (.split 2029567 .close (.invalid false) .close) .close) .close) .close) (.split 524287 (.split 528391 .close .close .close) .close .close) .close) (by decide +kernel)
theorem node778 : Closed I LiteralKeys.keys13 state778 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node779 : Closed I LiteralKeys.keys13 state779 :=
  Indexed.check _ .close (by decide +kernel)
theorem node780 : Closed I LiteralKeys.keys13 state780 :=
  Indexed.check _ .close (by decide +kernel)
theorem node781 : Closed I LiteralKeys.keys13 state781 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen13.Short7
