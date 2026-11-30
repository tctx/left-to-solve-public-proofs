import K19Short13R2States
namespace K19Middle.Frozen13.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1251 : Closed I LiteralKeys.keys13 state1251 :=
  Indexed.check _ (.split 2113567 .close (.split 2029567 .close (.invalid false) .close) .close) (by decide +kernel)
theorem node1260 : Closed I LiteralKeys.keys13 state1260 :=
  Indexed.check _ (.split 2113567 .close .close (.split 4074991 .close (.invalid false) (.split 4194271 .close (.invalid false) (.split 16842751 .close .close .close)))) (by decide +kernel)
theorem node1273 : Closed I LiteralKeys.keys13 state1273 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1274 : Closed I LiteralKeys.keys13 state1274 :=
  Indexed.check _ (.split 2096893 (.split 2113567 .close .close .close) (.split 2113567 .close (.split 2499967 .close (.split 4999933 (.split 16777183 (.split 16842751 .close .close .close) .close (.invalid true)) .close (.invalid true)) (.invalid true)) (.split 4194271 (.split 16842751 .close .close .close) (.invalid false) .close)) (.invalid true)) (by decide +kernel)
theorem node1303 : Closed I LiteralKeys.keys13 state1303 :=
  Indexed.check _ (.split 2096893 (.split 2113567 .close .close (.split 2499967 .close (.split 4999933 (.split 29212543 (.split 16842751 .close .close .close) .close (.invalid true)) .close (.invalid true)) (.invalid true))) .close (.invalid true)) (by decide +kernel)
theorem node1322 : Closed I LiteralKeys.keys13 state1322 :=
  Indexed.check _ (.invalid false) (by decide +kernel)
theorem node1323 : Closed I LiteralKeys.keys13 state1323 :=
  Indexed.check _ (.split 2096893 (.split 2113567 (.split 2499967 .close (.split 4999933 (.split 29212543 (.split 16842751 .close .close .close) .close (.invalid true)) .close (.invalid true)) (.invalid true)) .close (.split 2499967 .close .close (.invalid true))) .close (.invalid true)) (by decide +kernel)
theorem node1345 : Closed I LiteralKeys.keys13 state1345 :=
  Indexed.check _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen13.Short2
