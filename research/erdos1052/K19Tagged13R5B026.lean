import K19Tagged13R5States
import K19TaggedNoHash
namespace K19Middle.Frozen13.Tagged5
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1298 : Closed I LiteralKeys.keys13 state1298 :=
  TaggedList.closed 8 _ _ _ (.invalid false) (by decide +kernel)
theorem node1301 : Closed I LiteralKeys.keys13 state1301 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node1303 : Closed I LiteralKeys.keys13 state1303 :=
  TaggedList.closed 8 _ _ _ (.split 33554167 .close (.invalid false) (.split 134725567 .close (.invalid false) .close)) (by decide +kernel)
theorem node1310 : Closed I LiteralKeys.keys13 state1310 :=
  TaggedList.closed 8 _ _ _ (.invalid false) (by decide +kernel)
theorem node1315 : Closed I LiteralKeys.keys13 state1315 :=
  TaggedList.closed 8 _ _ _ (.split 538754833 .close (.invalid false) (.split 1043197951 .close (.split 1082142703 (.split 2086395901 (.split 2147483647 .close (.split 2164293631 .close .close .close) .close) (.split 2147483647 (.split 2164293631 .close .close .close) (.split 2164293631 .close .close (.split 4172791801 .close (.split 4311744511 .close .close .close) (.invalid true))) (.split 2164293631 .close .close .close)) (.invalid true)) (.invalid false) .close) (.invalid true))) (by decide +kernel)
theorem node1352 : Closed I LiteralKeys.keys13 state1352 :=
  TaggedList.closed 8 _ _ _ (.split 538754833 .close (.invalid false) (.split 1082142703 (.split 2147483647 (.split 2164293631 .close .close .close) (.split 2164293631 .close .close (.split 4311744511 .close .close (.split 4328587261 .close (.invalid false) .close))) (.split 2164293631 .close .close .close)) (.invalid false) .close)) (by decide +kernel)
theorem node1377 : Closed I LiteralKeys.keys13 state1377 :=
  TaggedList.closed 8 _ _ _ (.invalid true) (by decide +kernel)
theorem node1378 : Closed I LiteralKeys.keys13 state1378 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
end K19Middle.Frozen13.Tagged5
