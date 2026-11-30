import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node281 : Closed I LiteralKeys.keys13 state281 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node282 : Closed I LiteralKeys.keys13 state282 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node283 : Closed I LiteralKeys.keys13 state283 :=
  Indexed.check _ .close (by decide +kernel)
theorem node284 : Closed I LiteralKeys.keys13 state284 :=
  Indexed.check _ .close (by decide +kernel)
theorem node288 : Closed I LiteralKeys.keys13 state288 :=
  Indexed.check _ .close (by decide +kernel)
theorem node290 : Closed I LiteralKeys.keys13 state290 :=
  Indexed.check _ (.split 2096893 (.split 2113567 .close .close .close) (.split 2113567 .close .close (.split 2499967 .close (.split 4074991 .close (.invalid false) (.split 4194271 .close (.invalid false) (.split 16842751 .close (.split 29212543 .close (.invalid false) (.split 33554167 .close (.invalid false) .close)) .close))) (.invalid true))) (.invalid true)) (by decide +kernel)
theorem node318 : Closed I LiteralKeys.keys13 state318 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node320 : Closed I LiteralKeys.keys13 state320 :=
  Indexed.check _ (.split 2113567 .close .close .close) (by decide +kernel)
end K19Middle.Frozen13.Short7
