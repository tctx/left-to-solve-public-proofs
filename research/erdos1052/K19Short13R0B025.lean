import K19Short13R0States
namespace K19Middle.Frozen13.Short0
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node946 : Closed I LiteralKeys.keys13 state946 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node947 : Closed I LiteralKeys.keys13 state947 :=
  Indexed.check _ .close (by decide +kernel)
theorem node948 : Closed I LiteralKeys.keys13 state948 :=
  Indexed.check _ (.split 16842751 .close .close .close) (by decide +kernel)
theorem node952 : Closed I LiteralKeys.keys13 state952 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node953 : Closed I LiteralKeys.keys13 state953 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node954 : Closed I LiteralKeys.keys13 state954 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node955 : Closed I LiteralKeys.keys13 state955 :=
  Indexed.check _ .close (by decide +kernel)
theorem node959 : Closed I LiteralKeys.keys13 state959 :=
  Indexed.check _ (.split 16842751 .close (.split 29212543 (.split 67108351 .close (.invalid false) (.split 134725567 (.split 536866807 .close (.invalid false) (.split 2147483647 (.split 2164293631 .close .close .close) (.split 2164293631 .close .close .close) .close)) (.invalid false) .close)) .close (.invalid true)) .close) (by decide +kernel)
end K19Middle.Frozen13.Short0
