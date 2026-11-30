import K19Short13R0States
namespace K19Middle.Frozen13.Short0
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node897 : Closed I LiteralKeys.keys13 state897 :=
  Indexed.check _ .close (by decide +kernel)
theorem node899 : Closed I LiteralKeys.keys13 state899 :=
  Indexed.check _ .close (by decide +kernel)
theorem node903 : Closed I LiteralKeys.keys13 state903 :=
  Indexed.check _ .close (by decide +kernel)
theorem node906 : Closed I LiteralKeys.keys13 state906 :=
  Indexed.check _ .close (by decide +kernel)
theorem node908 : Closed I LiteralKeys.keys13 state908 :=
  Indexed.check _ .close (by decide +kernel)
theorem node910 : Closed I LiteralKeys.keys13 state910 :=
  Indexed.check _ .close (by decide +kernel)
theorem node911 : Closed I LiteralKeys.keys13 state911 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node912 : Closed I LiteralKeys.keys13 state912 :=
  Indexed.check _ (.split 134725567 (.split 134742007 .close (.split 269484013 (.split 536866807 .close (.invalid false) (.split 2147483647 (.split 523636471 .close .close (.invalid true)) (.split 2164293631 .close .close .close) .close)) (.split 536866807 .close (.invalid false) (.split 2147483647 (.split 2164293631 .close .close .close) (.split 2164293631 .close .close .close) .close)) (.invalid true)) (.invalid true)) (.invalid false) .close) (by decide +kernel)
end K19Middle.Frozen13.Short0
