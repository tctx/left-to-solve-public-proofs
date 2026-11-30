import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node538 : Closed I LiteralKeys.keys13 state538 :=
  Indexed.check _ .close (by decide +kernel)
theorem node540 : Closed I LiteralKeys.keys13 state540 :=
  Indexed.check _ .close (by decide +kernel)
theorem node541 : Closed I LiteralKeys.keys13 state541 :=
  Indexed.check _ .close (by decide +kernel)
theorem node543 : Closed I LiteralKeys.keys13 state543 :=
  Indexed.check _ .close (by decide +kernel)
theorem node545 : Closed I LiteralKeys.keys13 state545 :=
  Indexed.check _ .close (by decide +kernel)
theorem node546 : Closed I LiteralKeys.keys13 state546 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node548 : Closed I LiteralKeys.keys13 state548 :=
  Indexed.check _ (.split 2096893 (.split 2113567 .close .close .close) (.split 2113567 .close .close (.split 2499967 .close (.split 4194271 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) (.invalid true))) (.invalid true)) (by decide +kernel)
theorem node567 : Closed I LiteralKeys.keys13 state567 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
end K19Middle.Frozen13.Short7
