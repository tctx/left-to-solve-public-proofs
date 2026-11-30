import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1858 : Closed I LiteralKeys.keys13 state1858 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1859 : Closed I LiteralKeys.keys13 state1859 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1860 : Closed I LiteralKeys.keys13 state1860 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1861 : Closed I LiteralKeys.keys13 state1861 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1862 : Closed I LiteralKeys.keys13 state1862 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1863 : Closed I LiteralKeys.keys13 state1863 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1864 : Closed I LiteralKeys.keys13 state1864 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1865 : Closed I LiteralKeys.keys13 state1865 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen13.Short2
