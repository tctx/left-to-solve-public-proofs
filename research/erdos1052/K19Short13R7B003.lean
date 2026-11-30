import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node176 : Closed I LiteralKeys.keys13 state176 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node180 : Closed I LiteralKeys.keys13 state180 :=
  Indexed.check _ .close (by decide +kernel)
theorem node182 : Closed I LiteralKeys.keys13 state182 :=
  Indexed.check _ .close (by decide +kernel)
theorem node184 : Closed I LiteralKeys.keys13 state184 :=
  Indexed.check _ (.split 2113567 .close (.split 2029567 .close (.invalid false) .close) .close) (by decide +kernel)
theorem node193 : Closed I LiteralKeys.keys13 state193 :=
  Indexed.check _ (.split 2096893 (.split 2113567 .close .close .close) (.split 2113567 .close .close (.split 2499967 .close (.split 4074991 .close (.invalid false) (.split 4194271 .close (.invalid false) (.split 16842751 .close (.split 29212543 .close (.invalid false) (.split 33554167 .close (.invalid false) .close)) .close))) (.invalid true))) (.invalid true)) (by decide +kernel)
theorem node221 : Closed I LiteralKeys.keys13 state221 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node223 : Closed I LiteralKeys.keys13 state223 :=
  Indexed.check _ (.split 2113567 .close .close .close) (by decide +kernel)
theorem node228 : Closed I LiteralKeys.keys13 state228 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short7
