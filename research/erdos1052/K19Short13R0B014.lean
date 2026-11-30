import K19Short13R0States
namespace K19Middle.Frozen13.Short0
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node577 : Closed I LiteralKeys.keys13 state577 :=
  Indexed.check _ .close (by decide +kernel)
theorem node579 : Closed I LiteralKeys.keys13 state579 :=
  Indexed.check _ .close (by decide +kernel)
theorem node580 : Closed I LiteralKeys.keys13 state580 :=
  Indexed.check _ .close (by decide +kernel)
theorem node582 : Closed I LiteralKeys.keys13 state582 :=
  Indexed.check _ .close (by decide +kernel)
theorem node583 : Closed I LiteralKeys.keys13 state583 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node586 : Closed I LiteralKeys.keys13 state586 :=
  Indexed.check _ (.split 2499967 .close (.split 4074991 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) (.invalid true)) (by decide +kernel)
theorem node598 : Closed I LiteralKeys.keys13 state598 :=
  Indexed.check _ .close (by decide +kernel)
theorem node601 : Closed I LiteralKeys.keys13 state601 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short0
