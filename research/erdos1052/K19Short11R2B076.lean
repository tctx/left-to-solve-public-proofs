import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node5843 : Closed I LiteralKeys.keys11 state5843 :=
  Indexed.check _ .close (by decide +kernel)
theorem node5844 : Closed I LiteralKeys.keys11 state5844 :=
  Indexed.check _ (.split 1048447 (.split 2029567 .close (.invalid false) (.split 2113567 .close .close .close)) (.invalid false) (.split 2029567 (.split 2096893 (.split 2113567 (.split 4074991 .close (.invalid false) .close) .close .close) (.invalid false) .close) (.invalid false) .close)) (by decide +kernel)
theorem node5870 : Closed I LiteralKeys.keys11 state5870 :=
  Indexed.check _ (.split 2113567 .close .close (.split 4074991 .close (.invalid false) .close)) (by decide +kernel)
theorem node5877 : Closed I LiteralKeys.keys11 state5877 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node5878 : Closed I LiteralKeys.keys11 state5878 :=
  Indexed.check _ (.split 2113567 (.split 2499967 .close (.split 4194271 (.split 4999933 .close (.split 16777183 (.split 16842751 .close .close (.split 29212543 .close .close (.invalid true))) .close (.invalid true)) (.invalid true)) .close (.invalid true)) (.invalid true)) (.split 2499967 (.split 4194271 (.split 16842751 .close .close .close) .close (.invalid true)) .close (.invalid true)) .close) (by decide +kernel)
theorem node5909 : Closed I LiteralKeys.keys11 state5909 :=
  Indexed.check _ .close (by decide +kernel)
theorem node5910 : Closed I LiteralKeys.keys11 state5910 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node5911 : Closed I LiteralKeys.keys11 state5911 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
end K19Middle.Frozen11.Short2
