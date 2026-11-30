import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node3307 : Closed I LiteralKeys.keys11 state3307 :=
  Indexed.check _ (.split 528391 .close .close .close) (by decide +kernel)
theorem node3312 : Closed I LiteralKeys.keys11 state3312 :=
  Indexed.check _ .close (by decide +kernel)
theorem node3313 : Closed I LiteralKeys.keys11 state3313 :=
  Indexed.check _ .close (by decide +kernel)
theorem node3316 : Closed I LiteralKeys.keys11 state3316 :=
  Indexed.check _ (.split 2113567 .close (.split 2499967 .close (.split 4999933 (.split 16777183 (.split 16842751 .close .close (.split 29212543 .close .close (.invalid true))) .close (.invalid true)) .close (.invalid true)) (.invalid true)) (.split 4074991 .close (.invalid false) .close)) (by decide +kernel)
theorem node3338 : Closed I LiteralKeys.keys11 state3338 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node3339 : Closed I LiteralKeys.keys11 state3339 :=
  Indexed.check _ (.split 2113567 (.split 2499967 .close (.split 4999933 .close (.split 16777183 (.split 16842751 .close .close .close) .close (.invalid true)) (.invalid true)) (.invalid true)) (.split 2499967 (.split 16842751 .close .close .close) .close (.invalid true)) .close) (by decide +kernel)
theorem node3361 : Closed I LiteralKeys.keys11 state3361 :=
  Indexed.check _ .close (by decide +kernel)
theorem node3362 : Closed I LiteralKeys.keys11 state3362 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen11.Short2
