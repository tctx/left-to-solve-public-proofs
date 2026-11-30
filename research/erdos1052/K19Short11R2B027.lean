import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node2162 : Closed I LiteralKeys.keys11 state2162 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2164 : Closed I LiteralKeys.keys11 state2164 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2166 : Closed I LiteralKeys.keys11 state2166 :=
  Indexed.check _ (.split 2029567 .close (.invalid false) (.split 2113567 .close .close (.split 2096893 .close (.split 2499967 .close .close (.invalid true)) (.invalid true)))) (by decide +kernel)
theorem node2179 : Closed I LiteralKeys.keys11 state2179 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node2181 : Closed I LiteralKeys.keys11 state2181 :=
  Indexed.check _ (.split 2096893 (.split 2113567 .close (.split 2499967 .close .close (.invalid true)) (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true))) (.split 2113567 (.split 2499967 .close .close (.invalid true)) .close (.split 4074991 (.split 4194271 .close (.invalid false) .close) (.invalid false) .close)) (.invalid true)) (by decide +kernel)
theorem node2209 : Closed I LiteralKeys.keys11 state2209 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node2210 : Closed I LiteralKeys.keys11 state2210 :=
  Indexed.check _ (.split 4194271 (.split 2113567 .close .close .close) (.invalid false) .close) (by decide +kernel)
theorem node2217 : Closed I LiteralKeys.keys11 state2217 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen11.Short2
