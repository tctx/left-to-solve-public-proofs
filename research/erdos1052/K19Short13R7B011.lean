import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node483 : Closed I LiteralKeys.keys13 state483 :=
  Indexed.check _ (.split 263167 .close (.split 524287 .close .close .close) .close) (by decide +kernel)
theorem node491 : Closed I LiteralKeys.keys13 state491 :=
  Indexed.check _ (.split 524287 .close .close .close) (by decide +kernel)
theorem node495 : Closed I LiteralKeys.keys13 state495 :=
  Indexed.check _ (.split 524221 (.split 524287 .close .close (.split 528391 .close .close .close)) (.split 524287 .close .close (.split 528391 .close .close (.split 2499967 (.split 2113567 .close .close .close) .close (.invalid true)))) (.invalid true)) (by decide +kernel)
theorem node517 : Closed I LiteralKeys.keys13 state517 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close (.split 2029567 .close (.invalid false) (.split 2113567 .close .close .close)) .close) .close) (by decide +kernel)
theorem node530 : Closed I LiteralKeys.keys13 state530 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node534 : Closed I LiteralKeys.keys13 state534 :=
  Indexed.check _ .close (by decide +kernel)
theorem node535 : Closed I LiteralKeys.keys13 state535 :=
  Indexed.check _ .close (by decide +kernel)
theorem node537 : Closed I LiteralKeys.keys13 state537 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short7
