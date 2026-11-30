import K19Short13R7States
namespace K19Middle.Frozen13.Short7
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node713 : Closed I LiteralKeys.keys13 state713 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node714 : Closed I LiteralKeys.keys13 state714 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node715 : Closed I LiteralKeys.keys13 state715 :=
  Indexed.check _ .close (by decide +kernel)
theorem node716 : Closed I LiteralKeys.keys13 state716 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node719 : Closed I LiteralKeys.keys13 state719 :=
  Indexed.check _ .close (by decide +kernel)
theorem node721 : Closed I LiteralKeys.keys13 state721 :=
  Indexed.check _ .close (by decide +kernel)
theorem node722 : Closed I LiteralKeys.keys13 state722 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node724 : Closed I LiteralKeys.keys13 state724 :=
  Indexed.check _ (.split 263167 .close .close (.split 524287 .close .close .close)) (by decide +kernel)
end K19Middle.Frozen13.Short7
