import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node3756 : Closed I LiteralKeys.keys11 state3756 :=
  Indexed.check _ .close (by decide +kernel)
theorem node3757 : Closed I LiteralKeys.keys11 state3757 :=
  Indexed.check _ .close (by decide +kernel)
theorem node3759 : Closed I LiteralKeys.keys11 state3759 :=
  Indexed.check _ (.split 4194271 .close .close (.invalid true)) (by decide +kernel)
theorem node3764 : Closed I LiteralKeys.keys11 state3764 :=
  Indexed.check _ (.split 4194271 (.split 4999933 .close (.split 16842751 .close .close (.split 29212543 .close (.split 67108351 .close .close (.invalid true)) (.invalid true))) (.invalid true)) (.split 4999933 (.split 16842751 .close .close (.split 29212543 (.split 33554167 .close .close (.invalid true)) .close (.invalid true))) .close (.invalid true)) (.invalid true)) (by decide +kernel)
theorem node3792 : Closed I LiteralKeys.keys11 state3792 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node3793 : Closed I LiteralKeys.keys11 state3793 :=
  Indexed.check _ (.split 4194271 (.split 4999933 (.split 16842751 .close .close (.split 29212543 (.split 67108351 .close .close (.invalid true)) .close (.invalid true))) .close (.invalid true)) .close (.invalid true)) (by decide +kernel)
theorem node3809 : Closed I LiteralKeys.keys11 state3809 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node3810 : Closed I LiteralKeys.keys11 state3810 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
end K19Middle.Frozen11.Short2
