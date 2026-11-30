import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node138 : Closed I LiteralKeys.keys13 state138 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node142 : Closed I LiteralKeys.keys13 state142 :=
  Indexed.check _ .close (by decide +kernel)
theorem node144 : Closed I LiteralKeys.keys13 state144 :=
  Indexed.check _ .close (by decide +kernel)
theorem node145 : Closed I LiteralKeys.keys13 state145 :=
  Indexed.check _ .close (by decide +kernel)
theorem node147 : Closed I LiteralKeys.keys13 state147 :=
  Indexed.check _ .close (by decide +kernel)
theorem node149 : Closed I LiteralKeys.keys13 state149 :=
  Indexed.check _ .close (by decide +kernel)
theorem node152 : Closed I LiteralKeys.keys13 state152 :=
  Indexed.check _ (.split 2113567 .close (.split 2499967 .close (.split 4074991 (.split 4194271 .close (.invalid false) (.split 16842751 .close .close .close)) (.invalid false) (.split 4194271 (.split 16842751 .close .close .close) (.invalid false) .close)) (.invalid true)) .close) (by decide +kernel)
theorem node174 : Closed I LiteralKeys.keys13 state174 :=
  Indexed.check _ (.split 2113567 (.split 2499967 .close (.split 4999933 (.split 29212543 (.split 16842751 .close .close .close) .close (.invalid true)) .close (.invalid true)) (.invalid true)) .close .close) (by decide +kernel)
end K19Middle.Frozen13.Short2
