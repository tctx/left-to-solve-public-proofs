import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node2 : Closed I LiteralKeys.keys13 state2 :=
  Indexed.check _ (.split 8221 .close (.split 16447 .close .close .close) (.invalid true)) (by decide +kernel)
theorem node12 : Closed I LiteralKeys.keys13 state12 :=
  Indexed.check _ .close (by decide +kernel)
theorem node14 : Closed I LiteralKeys.keys13 state14 :=
  Indexed.check _ .close (by decide +kernel)
theorem node16 : Closed I LiteralKeys.keys13 state16 :=
  Indexed.check _ .close (by decide +kernel)
theorem node18 : Closed I LiteralKeys.keys13 state18 :=
  Indexed.check _ (.split 263167 .close .close (.split 524287 .close .close (.split 262111 .close (.split 2029567 .close (.invalid false) .close) (.invalid true)))) (by decide +kernel)
theorem node31 : Closed I LiteralKeys.keys13 state31 :=
  Indexed.check _ (.split 228223 (.split 262111 (.split 263167 .close .close (.split 2029567 .close (.invalid false) .close)) .close (.invalid true)) .close (.invalid true)) (by decide +kernel)
theorem node46 : Closed I LiteralKeys.keys13 state46 :=
  Indexed.check _ (.split 263167 .close (.split 524287 .close (.split 528391 .close .close (.split 1048447 .close (.split 1048573 .close (.split 2096893 .close (.split 2113567 .close (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) .close) (.invalid true)) (.invalid true)) (.invalid true))) .close) .close) (by decide +kernel)
theorem node76 : Closed I LiteralKeys.keys13 state76 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close .close .close) .close) (by decide +kernel)
end K19Middle.Frozen13.Short2
