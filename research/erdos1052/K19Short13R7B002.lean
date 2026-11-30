import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node77 : Closed I LiteralKeys.keys13 state77 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node78 : Closed I LiteralKeys.keys13 state78 :=
  Indexed.check _ (.split 2029567 (.split 4194271 (.split 2113567 .close .close (.split 4074991 .close (.invalid false) .close)) (.invalid false) (.split 2113567 .close .close .close)) (.invalid false) (.split 2096893 (.split 2499967 .close .close (.invalid true)) (.split 2113567 (.split 4194271 (.split 16842751 .close .close .close) (.invalid false) .close) (.split 2499967 .close .close (.invalid true)) .close) (.invalid true))) (by decide +kernel)
theorem node112 : Closed I LiteralKeys.keys13 state112 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node113 : Closed I LiteralKeys.keys13 state113 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close (.split 2029567 .close (.invalid false) .close) .close) .close) (by decide +kernel)
theorem node124 : Closed I LiteralKeys.keys13 state124 :=
  Indexed.check _ (.split 524221 (.split 524287 .close .close (.split 528391 .close .close .close)) (.split 524287 .close .close (.split 528391 .close .close (.split 2499967 (.split 2113567 .close .close .close) .close (.invalid true)))) (.invalid true)) (by decide +kernel)
theorem node146 : Closed I LiteralKeys.keys13 state146 :=
  Indexed.check _ .close (by decide +kernel)
theorem node147 : Closed I LiteralKeys.keys13 state147 :=
  Indexed.check _ (.split 524221 (.split 524287 (.split 528391 .close (.split 2029567 .close (.invalid false) .close) .close) (.split 528391 (.split 2029567 .close (.invalid false) .close) .close .close) .close) (.split 524287 (.split 528391 (.split 2029567 .close (.invalid false) .close) .close .close) .close .close) (.invalid true)) (by decide +kernel)
theorem node175 : Closed I LiteralKeys.keys13 state175 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen13.Short7
