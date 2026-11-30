import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node947 : Closed I LiteralKeys.keys13 state947 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node948 : Closed I LiteralKeys.keys13 state948 :=
  Indexed.check _ .close (by decide +kernel)
theorem node949 : Closed I LiteralKeys.keys13 state949 :=
  Indexed.check _ (.split 2029567 .close (.invalid false) .close) (by decide +kernel)
theorem node953 : Closed I LiteralKeys.keys13 state953 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close .close (.split 1048447 .close (.split 1048573 .close (.split 2096893 .close (.split 2113567 .close (.split 2499967 .close .close (.invalid true)) .close) (.invalid true)) (.invalid true)) (.invalid true))) .close) (by decide +kernel)
theorem node977 : Closed I LiteralKeys.keys13 state977 :=
  Indexed.check _ (.split 2029567 .close (.invalid false) .close) (by decide +kernel)
theorem node982 : Closed I LiteralKeys.keys13 state982 :=
  Indexed.check _ .close (by decide +kernel)
theorem node984 : Closed I LiteralKeys.keys13 state984 :=
  Indexed.check _ .close (by decide +kernel)
theorem node987 : Closed I LiteralKeys.keys13 state987 :=
  Indexed.check _ (.split 2113567 .close .close (.split 4194271 .close (.invalid false) (.split 16842751 .close .close .close))) (by decide +kernel)
end K19Middle.Frozen13.Short2
