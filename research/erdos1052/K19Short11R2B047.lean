import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node3813 : Closed I LiteralKeys.keys11 state3813 :=
  Indexed.check _ (.split 4194271 .close .close (.invalid true)) (by decide +kernel)
theorem node3818 : Closed I LiteralKeys.keys11 state3818 :=
  Indexed.check _ (.split 4194271 (.split 4999933 .close (.split 16842751 .close .close (.split 29212543 .close (.split 67108351 .close .close (.invalid true)) (.invalid true))) (.invalid true)) (.split 4999933 (.split 16842751 .close .close (.split 29212543 (.split 33554167 .close .close (.invalid true)) .close (.invalid true))) .close (.invalid true)) (.invalid true)) (by decide +kernel)
theorem node3846 : Closed I LiteralKeys.keys11 state3846 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node3847 : Closed I LiteralKeys.keys11 state3847 :=
  Indexed.check _ (.split 4194271 (.split 4999933 (.split 16842751 .close .close (.split 29212543 (.split 67108351 .close .close (.invalid true)) .close (.invalid true))) .close (.invalid true)) .close (.invalid true)) (by decide +kernel)
theorem node3863 : Closed I LiteralKeys.keys11 state3863 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node3864 : Closed I LiteralKeys.keys11 state3864 :=
  Indexed.check _ (.split 2499967 (.split 4194271 .close .close (.invalid true)) .close (.invalid true)) (by decide +kernel)
theorem node3871 : Closed I LiteralKeys.keys11 state3871 :=
  Indexed.check _ .close (by decide +kernel)
theorem node3872 : Closed I LiteralKeys.keys11 state3872 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
end K19Middle.Frozen11.Short2
