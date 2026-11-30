import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1850 : Closed I LiteralKeys.keys13 state1850 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1851 : Closed I LiteralKeys.keys13 state1851 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1852 : Closed I LiteralKeys.keys13 state1852 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1853 : Closed I LiteralKeys.keys13 state1853 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1854 : Closed I LiteralKeys.keys13 state1854 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1855 : Closed I LiteralKeys.keys13 state1855 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node1856 : Closed I LiteralKeys.keys13 state1856 :=
  Indexed.check _ .close (by decide +kernel)
theorem node1857 : Closed I LiteralKeys.keys13 state1857 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen13.Short2
