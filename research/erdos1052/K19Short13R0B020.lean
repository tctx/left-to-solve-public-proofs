import K19Short13R0States
namespace K19Middle.Frozen13.Short0
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node746 : Closed I LiteralKeys.keys13 state746 :=
  Indexed.check _ .close (by decide +kernel)
theorem node747 : Closed I LiteralKeys.keys13 state747 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node749 : Closed I LiteralKeys.keys13 state749 :=
  Indexed.check _ (.split 134742007 .close (.split 234600007 (.split 269484013 .close (.split 278590183 .close .close (.invalid true)) (.invalid true)) (.split 269484013 .close .close (.invalid true)) (.invalid true)) (.invalid true)) (by decide +kernel)
theorem node767 : Closed I LiteralKeys.keys13 state767 :=
  Indexed.check _ (.split 536866807 (.split 1082142703 (.split 2164293631 .close (.split 2147483647 .close .close (.split 4311744511 .close .close .close)) .close) (.invalid false) (.split 2086395391 .close (.split 2147477503 (.split 2164293631 .close (.split 2147483647 (.split 4311744511 .close .close .close) (.split 4311744511 .close .close .close) .close) .close) (.invalid false) .close) (.invalid true))) (.invalid false) .close) (by decide +kernel)
theorem node801 : Closed I LiteralKeys.keys13 state801 :=
  Indexed.check _ .close (by decide +kernel)
theorem node802 : Closed I LiteralKeys.keys13 state802 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node803 : Closed I LiteralKeys.keys13 state803 :=
  Indexed.check _ .close (by decide +kernel)
theorem node804 : Closed I LiteralKeys.keys13 state804 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen13.Short0
