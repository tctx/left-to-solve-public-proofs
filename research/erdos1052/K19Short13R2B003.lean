import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node190 : Closed I LiteralKeys.keys13 state190 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node191 : Closed I LiteralKeys.keys13 state191 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node192 : Closed I LiteralKeys.keys13 state192 :=
  Indexed.check _ .close (by decide +kernel)
theorem node193 : Closed I LiteralKeys.keys13 state193 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node194 : Closed I LiteralKeys.keys13 state194 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node195 : Closed I LiteralKeys.keys13 state195 :=
  Indexed.check _ .close (by decide +kernel)
theorem node197 : Closed I LiteralKeys.keys13 state197 :=
  Indexed.check _ (.split 528391 .close .close (.split 1048447 (.split 2113567 .close (.split 2499967 .close (.split 4999933 (.split 16842751 .close .close .close) .close (.invalid true)) (.invalid true)) .close) .close (.invalid true))) (by decide +kernel)
theorem node216 : Closed I LiteralKeys.keys13 state216 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short2
