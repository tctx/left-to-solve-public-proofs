import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node542 : Closed I LiteralKeys.keys13 state542 :=
  Indexed.check _ .close (by decide +kernel)
theorem node546 : Closed I LiteralKeys.keys13 state546 :=
  Indexed.check _ .close (by decide +kernel)
theorem node548 : Closed I LiteralKeys.keys13 state548 :=
  Indexed.check _ (.split 1043197951 .close (.invalid false) (.split 1073733343 (.split 2086395901 .close (.invalid false) (.split 2147483647 .close .close (.split 2164293631 .close .close .close))) .close (.invalid true))) (by decide +kernel)
theorem node564 : Closed I LiteralKeys.keys13 state564 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node565 : Closed I LiteralKeys.keys13 state565 :=
  Indexed.check _ (.split 1073733343 (.split 2147477503 (.split 2147483647 .close .close (.split 2164293631 .close .close .close)) (.invalid false) (.split 2147483647 (.split 2164293631 .close .close .close) (.split 2164293631 .close .close (.split 4311744511 .close .close .close)) (.split 2164293631 .close (.split 4311744511 .close .close (.split 4328587261 .close .close (.invalid true))) .close))) .close (.invalid true)) (by decide +kernel)
theorem node599 : Closed I LiteralKeys.keys13 state599 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node600 : Closed I LiteralKeys.keys13 state600 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node601 : Closed I LiteralKeys.keys13 state601 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short2
