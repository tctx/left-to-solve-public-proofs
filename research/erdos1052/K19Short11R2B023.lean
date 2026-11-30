import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1886 : Closed I LiteralKeys.keys11 state1886 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1888 : Closed I LiteralKeys.keys11 state1888 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1890 : Closed I LiteralKeys.keys11 state1890 :=
  Indexed.check _ (.split 2029567 .close (.invalid false) (.split 2113567 .close .close .close)) (by decide +kernel)
theorem node1897 : Closed I LiteralKeys.keys11 state1897 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1898 : Closed I LiteralKeys.keys11 state1898 :=
  Indexed.check _ (.split 2029567 (.split 2096893 (.split 2113567 .close .close .close) (.split 2113567 .close (.split 4074991 .close (.invalid false) (.split 4194271 .close (.invalid false) .close)) (.split 4074991 (.split 4194271 .close (.invalid false) .close) (.invalid false) .close)) (.invalid true)) (.invalid false) (.split 4194271 (.split 2113567 .close .close .close) (.invalid false) .close)) (by decide +kernel)
theorem node1929 : Closed I LiteralKeys.keys11 state1929 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1930 : Closed I LiteralKeys.keys11 state1930 :=
  Indexed.check _ (.split 1048447 .close (.split 1048573 .close (.invalid false) (.split 2029567 .close (.invalid false) (.split 2096893 (.split 2113567 .close .close (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true))) (.split 2113567 .close .close (.split 2499967 (.split 16842751 .close .close .close) .close (.invalid true))) (.invalid true)))) (.invalid true)) (by decide +kernel)
theorem node1962 : Closed I LiteralKeys.keys11 state1962 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen11.Short2
