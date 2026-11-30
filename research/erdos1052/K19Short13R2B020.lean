import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node774 : Closed I LiteralKeys.keys13 state774 :=
  Indexed.check _ .close (by decide +kernel)
theorem node776 : Closed I LiteralKeys.keys13 state776 :=
  Indexed.check _ .close (by decide +kernel)
theorem node777 : Closed I LiteralKeys.keys13 state777 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node780 : Closed I LiteralKeys.keys13 state780 :=
  Indexed.check _ (.split 2113567 .close .close (.split 2499967 .close (.split 4074991 (.split 4194271 (.split 16842751 .close .close .close) (.split 4999933 (.split 16842751 .close .close (.split 29212543 (.split 33554167 .close .close (.invalid true)) .close (.invalid true))) .close (.invalid true)) (.invalid true)) (.invalid false) .close) (.invalid true))) (by decide +kernel)
theorem node808 : Closed I LiteralKeys.keys13 state808 :=
  Indexed.check _ (.split 2113567 .close .close (.split 2499967 (.split 4194271 .close .close (.invalid true)) .close (.invalid true))) (by decide +kernel)
theorem node818 : Closed I LiteralKeys.keys13 state818 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
theorem node819 : Closed I LiteralKeys.keys13 state819 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node820 : Closed I LiteralKeys.keys13 state820 :=
  Indexed.check _ (.split 2113567 (.split 16842751 .close .close .close) (.split 16842751 .close .close .close) .close) (by decide +kernel)
end K19Middle.Frozen13.Short2
