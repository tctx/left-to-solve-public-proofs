import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node936 : Closed I LiteralKeys.keys13 state936 :=
  Indexed.check _ .close (by decide +kernel)
theorem node937 : Closed I LiteralKeys.keys13 state937 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node938 : Closed I LiteralKeys.keys13 state938 :=
  Indexed.check _ .close (by decide +kernel)
theorem node939 : Closed I LiteralKeys.keys13 state939 :=
  Indexed.check _ .close (by decide +kernel)
theorem node940 : Closed I LiteralKeys.keys13 state940 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node941 : Closed I LiteralKeys.keys13 state941 :=
  Indexed.check _ (.split 2499967 .close .close (.invalid true)) (by decide +kernel)
theorem node945 : Closed I LiteralKeys.keys13 state945 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node946 : Closed I LiteralKeys.keys13 state946 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen13.Short2
