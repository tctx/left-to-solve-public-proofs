import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node437 : Closed I LiteralKeys.keys13 state437 :=
  Indexed.check _ .close (by decide +kernel)
theorem node439 : Closed I LiteralKeys.keys13 state439 :=
  Indexed.check _ .close (by decide +kernel)
theorem node440 : Closed I LiteralKeys.keys13 state440 :=
  Indexed.check _ .close (by decide +kernel)
theorem node442 : Closed I LiteralKeys.keys13 state442 :=
  Indexed.check _ .close (by decide +kernel)
theorem node444 : Closed I LiteralKeys.keys13 state444 :=
  Indexed.check _ .close (by decide +kernel)
theorem node446 : Closed I LiteralKeys.keys13 state446 :=
  Indexed.check _ .close (by decide +kernel)
theorem node447 : Closed I LiteralKeys.keys13 state447 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node449 : Closed I LiteralKeys.keys13 state449 :=
  Indexed.check _ (.split 2096893 (.split 2113567 .close .close .close) (.split 2113567 .close .close (.split 2499967 .close (.split 4074991 (.split 4194271 .close (.split 4999933 (.split 16842751 .close .close .close) .close (.invalid true)) (.invalid true)) (.invalid false) .close) (.invalid true))) (.invalid true)) (by decide +kernel)
end K19Middle.Frozen13.Short2
