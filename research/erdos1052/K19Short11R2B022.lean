import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1864 : Closed I LiteralKeys.keys11 state1864 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1865 : Closed I LiteralKeys.keys11 state1865 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1866 : Closed I LiteralKeys.keys11 state1866 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1867 : Closed I LiteralKeys.keys11 state1867 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1868 : Closed I LiteralKeys.keys11 state1868 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1872 : Closed I LiteralKeys.keys11 state1872 :=
  Indexed.check _ (.split 524287 .close .close .close) (by decide +kernel)
theorem node1877 : Closed I LiteralKeys.keys11 state1877 :=
  Indexed.check _ (.split 528391 .close .close .close) (by decide +kernel)
theorem node1881 : Closed I LiteralKeys.keys11 state1881 :=
  Indexed.check _ (.split 2029567 .close (.invalid false) .close) (by decide +kernel)
end K19Middle.Frozen11.Short2
