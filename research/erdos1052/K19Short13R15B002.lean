import K19Short13R15States
namespace K19Middle.Frozen13.Short15
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node222 : Closed I LiteralKeys.keys13 state222 :=
  Indexed.check _ .close (by decide +kernel)
theorem node224 : Closed I LiteralKeys.keys13 state224 :=
  Indexed.check _ .close (by decide +kernel)
theorem node225 : Closed I LiteralKeys.keys13 state225 :=
  Indexed.check _ .close (by decide +kernel)
theorem node227 : Closed I LiteralKeys.keys13 state227 :=
  Indexed.check _ (.split 80311471 .close (.invalid false) .close) (by decide +kernel)
theorem node231 : Closed I LiteralKeys.keys13 state231 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node238 : Closed I LiteralKeys.keys13 state238 :=
  Indexed.check _ (.split 2164293631 .close .close (.split 2147483647 .close (.split 4311744511 .close .close .close) .close)) (by decide +kernel)
theorem node248 : Closed I LiteralKeys.keys13 state248 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node251 : Closed I LiteralKeys.keys13 state251 :=
  Indexed.check _ (.split 2147477503 (.split 2147483647 .close .close (.split 2164293631 .close .close .close)) (.invalid false) (.split 2147483647 (.split 2164293631 .close .close .close) (.split 2164293631 .close .close (.split 4311744511 .close .close .close)) (.split 2164293631 .close (.split 4327139911 .close (.invalid false) .close) .close))) (by decide +kernel)
end K19Middle.Frozen13.Short15
