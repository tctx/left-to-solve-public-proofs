import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1866 : Closed I LiteralKeys.keys13 state1866 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1867 : Closed I LiteralKeys.keys13 state1867 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1868 : Closed I LiteralKeys.keys13 state1868 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1869 : Closed I LiteralKeys.keys13 state1869 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1870 : Closed I LiteralKeys.keys13 state1870 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1871 : Closed I LiteralKeys.keys13 state1871 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1872 : Closed I LiteralKeys.keys13 state1872 :=
  Indexed.check _ (.split 2113567 (.split 4194271 (.split 16777183 (.split 16842751 .close .close .close) (.invalid false) .close) (.invalid false) .close) (.split 2499967 .close .close (.invalid true)) .close) (by decide +kernel)
theorem node1888 : Closed I LiteralKeys.keys13 state1888 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
end K19Middle.Frozen13.Short2
