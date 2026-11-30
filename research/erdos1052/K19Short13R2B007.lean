import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node340 : Closed I LiteralKeys.keys13 state340 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node342 : Closed I LiteralKeys.keys13 state342 :=
  Indexed.check _ .close (by decide +kernel)
theorem node344 : Closed I LiteralKeys.keys13 state344 :=
  Indexed.check _ .close (by decide +kernel)
theorem node347 : Closed I LiteralKeys.keys13 state347 :=
  Indexed.check _ (.split 263167 .close (.split 524287 .close .close .close) (.split 524287 .close .close .close)) (by decide +kernel)
theorem node358 : Closed I LiteralKeys.keys13 state358 :=
  Indexed.check _ (.split 263167 .close (.split 524287 .close .close .close) (.split 524287 .close .close .close)) (by decide +kernel)
theorem node369 : Closed I LiteralKeys.keys13 state369 :=
  Indexed.check _ (.split 524287 .close .close .close) (by decide +kernel)
theorem node373 : Closed I LiteralKeys.keys13 state373 :=
  Indexed.check _ (.split 524287 .close .close (.split 524221 .close (.split 528391 .close .close .close) (.invalid true))) (by decide +kernel)
theorem node384 : Closed I LiteralKeys.keys13 state384 :=
  Indexed.check _ (.split 524287 .close .close (.split 528391 .close .close .close)) (by decide +kernel)
end K19Middle.Frozen13.Short2
