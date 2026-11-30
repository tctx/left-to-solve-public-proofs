import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1889 : Closed I LiteralKeys.keys13 state1889 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1890 : Closed I LiteralKeys.keys13 state1890 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1891 : Closed I LiteralKeys.keys13 state1891 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1892 : Closed I LiteralKeys.keys13 state1892 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1893 : Closed I LiteralKeys.keys13 state1893 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1898 : Closed I LiteralKeys.keys13 state1898 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1900 : Closed I LiteralKeys.keys13 state1900 :=
  Indexed.check _ (.split 2113567 .close .close (.split 2499967 .close (.split 4999933 (.split 29212543 (.split 16842751 .close .close .close) .close (.invalid true)) .close (.invalid true)) (.invalid true))) (by decide +kernel)
theorem node1916 : Closed I LiteralKeys.keys13 state1916 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
end K19Middle.Frozen13.Short2
