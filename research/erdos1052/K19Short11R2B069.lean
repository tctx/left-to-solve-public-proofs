import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node5297 : Closed I LiteralKeys.keys11 state5297 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node5301 : Closed I LiteralKeys.keys11 state5301 :=
  Indexed.check _ (.split 524287 .close .close .close) (by decide +kernel)
theorem node5306 : Closed I LiteralKeys.keys11 state5306 :=
  Indexed.check _ .close (by decide +kernel)
theorem node5307 : Closed I LiteralKeys.keys11 state5307 :=
  Indexed.check _ (.split 528391 .close .close .close) (by decide +kernel)
theorem node5311 : Closed I LiteralKeys.keys11 state5311 :=
  Indexed.check _ (.split 528391 .close (.split 1048447 .close (.invalid false) (.split 1048573 .close (.invalid false) (.split 2029567 .close (.invalid false) (.split 2096893 .close (.invalid false) (.split 2113567 .close .close (.split 2499967 (.split 4194271 .close (.split 16842751 .close .close (.split 64946143 (.split 134742007 .close (.invalid false) .close) (.invalid false) .close)) (.invalid true)) .close (.invalid true))))))) .close) (by decide +kernel)
theorem node5346 : Closed I LiteralKeys.keys11 state5346 :=
  Indexed.check _ (.split 528391 .close .close .close) (by decide +kernel)
theorem node5351 : Closed I LiteralKeys.keys11 state5351 :=
  Indexed.check _ .close (by decide +kernel)
theorem node5353 : Closed I LiteralKeys.keys11 state5353 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen11.Short2
