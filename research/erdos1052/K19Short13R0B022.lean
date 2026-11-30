import K19Short13R0States
namespace K19Middle.Frozen13.Short0
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node813 : Closed I LiteralKeys.keys13 state813 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node814 : Closed I LiteralKeys.keys13 state814 :=
  Indexed.check _ .close (by decide +kernel)
theorem node815 : Closed I LiteralKeys.keys13 state815 :=
  Indexed.check _ (.split 2113567 (.split 2499967 .close .close (.invalid true)) .close .close) (by decide +kernel)
theorem node822 : Closed I LiteralKeys.keys13 state822 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node823 : Closed I LiteralKeys.keys13 state823 :=
  Indexed.check _ .close (by decide +kernel)
theorem node824 : Closed I LiteralKeys.keys13 state824 :=
  Indexed.check _ .close (by decide +kernel)
theorem node825 : Closed I LiteralKeys.keys13 state825 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node826 : Closed I LiteralKeys.keys13 state826 :=
  Indexed.check _ (.split 524287 (.split 528391 .close .close .close) .close .close) (by decide +kernel)
end K19Middle.Frozen13.Short0
