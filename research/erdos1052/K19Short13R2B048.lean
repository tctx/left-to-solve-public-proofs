import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1994 : Closed I LiteralKeys.keys13 state1994 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1995 : Closed I LiteralKeys.keys13 state1995 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1999 : Closed I LiteralKeys.keys13 state1999 :=
  Indexed.check _ (.split 2113567 .close .close (.split 2499967 .close (.split 4999933 (.split 29212543 (.split 16842751 .close .close .close) .close (.invalid true)) .close (.invalid true)) (.invalid true))) (by decide +kernel)
theorem node2015 : Closed I LiteralKeys.keys13 state2015 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node2016 : Closed I LiteralKeys.keys13 state2016 :=
  Indexed.check _ (.split 2113567 (.split 2499967 .close (.split 4999933 (.split 29212543 (.split 16842751 .close .close .close) .close (.invalid true)) .close (.invalid true)) (.invalid true)) .close (.split 2499967 .close .close (.invalid true))) (by decide +kernel)
theorem node2035 : Closed I LiteralKeys.keys13 state2035 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2036 : Closed I LiteralKeys.keys13 state2036 :=
  Indexed.check _ .close (by decide +kernel)
theorem node2037 : Closed I LiteralKeys.keys13 state2037 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen13.Short2
