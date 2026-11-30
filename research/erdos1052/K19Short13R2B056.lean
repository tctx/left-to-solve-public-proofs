import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node2359 : Closed I LiteralKeys.keys13 state2359 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2360 : Closed I LiteralKeys.keys13 state2360 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2362 : Closed I LiteralKeys.keys13 state2362 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2364 : Closed I LiteralKeys.keys13 state2364 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2366 : Closed I LiteralKeys.keys13 state2366 :=
  Indexed.check _ (.split 262111 .close (.invalid false) .close) (by decide +kernel)
theorem node2371 : Closed I LiteralKeys.keys13 state2371 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2374 : Closed I LiteralKeys.keys13 state2374 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2376 : Closed I LiteralKeys.keys13 state2376 :=
  Indexed.check _ (.split 528391 .close (.split 1048447 (.split 2029567 (.split 2113567 (.split 4074991 .close (.invalid false) .close) (.split 4074991 .close (.invalid false) .close) .close) (.invalid false) .close) (.invalid false) .close) .close) (by decide +kernel)
end K19Middle.Frozen13.Short2
