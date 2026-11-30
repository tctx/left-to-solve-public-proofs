import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node383 : Closed I LiteralKeys.keys13 state383 :=
  Indexed.check _ .close (by decide +kernel)
theorem node384 : Closed I LiteralKeys.keys13 state384 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node385 : Closed I LiteralKeys.keys13 state385 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node386 : Closed I LiteralKeys.keys13 state386 :=
  Indexed.check _ .close (by decide +kernel)
theorem node387 : Closed I LiteralKeys.keys13 state387 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node388 : Closed I LiteralKeys.keys13 state388 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node389 : Closed I LiteralKeys.keys13 state389 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node390 : Closed I LiteralKeys.keys13 state390 :=
  Indexed.check _ (.split 1048447 (.split 2499967 (.split 2113567 .close .close .close) .close (.invalid true)) .close (.invalid true)) (by decide +kernel)
end K19Middle.Frozen13.Short7
