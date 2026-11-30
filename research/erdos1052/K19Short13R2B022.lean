import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node845 : Closed I LiteralKeys.keys13 state845 :=
  Indexed.check _ .close (by decide +kernel)
theorem node847 : Closed I LiteralKeys.keys13 state847 :=
  Indexed.check _ .close (by decide +kernel)
theorem node849 : Closed I LiteralKeys.keys13 state849 :=
  Indexed.check _ .close (by decide +kernel)
theorem node851 : Closed I LiteralKeys.keys13 state851 :=
  Indexed.check _ (.split 2499967 .close .close (.invalid true)) (by decide +kernel)
theorem node856 : Closed I LiteralKeys.keys13 state856 :=
  Indexed.check _ (.split 2113567 .close .close (.split 2096893 .close (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) (.invalid true))) (by decide +kernel)
theorem node869 : Closed I LiteralKeys.keys13 state869 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node871 : Closed I LiteralKeys.keys13 state871 :=
  Indexed.check _ (.split 2113567 .close (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) .close) (by decide +kernel)
theorem node882 : Closed I LiteralKeys.keys13 state882 :=
  Indexed.check _ (.split 2499967 .close (.split 4999933 .close .close (.invalid true)) (.invalid true)) (by decide +kernel)
end K19Middle.Frozen13.Short2
