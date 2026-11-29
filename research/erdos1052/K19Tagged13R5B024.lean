import K19Tagged13R5States
import K19TaggedNoHash
namespace K19Middle.Frozen13.Tagged5
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1186 : Closed I LiteralKeys.keys13 state1186 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node1187 : Closed I LiteralKeys.keys13 state1187 :=
  TaggedList.closed 8 _ _ _ (.invalid true) (by decide +kernel)
theorem node1189 : Closed I LiteralKeys.keys13 state1189 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node1191 : Closed I LiteralKeys.keys13 state1191 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node1192 : Closed I LiteralKeys.keys13 state1192 :=
  TaggedList.closed 8 _ _ _ (.invalid false) (by decide +kernel)
theorem node1194 : Closed I LiteralKeys.keys13 state1194 :=
  TaggedList.closed 8 _ _ _ (.split 2029567 (.split 2096893 .close (.invalid false) (.split 2113567 .close .close (.split 2499967 .close .close (.invalid true)))) (.split 2096893 .close (.invalid false) (.split 2113567 .close .close (.split 2499967 .close (.split 4194271 .close (.invalid false) (.split 4999933 (.split 16777183 (.split 16842751 .close .close .close) (.invalid false) .close) .close (.invalid true))) (.invalid true)))) (.invalid true)) (by decide +kernel)
theorem node1228 : Closed I LiteralKeys.keys13 state1228 :=
  TaggedList.closed 8 _ _ _ (.invalid false) (by decide +kernel)
theorem node1230 : Closed I LiteralKeys.keys13 state1230 :=
  TaggedList.closed 8 _ _ _ (.split 2096893 (.split 2113567 (.split 2499967 .close .close (.invalid true)) (.split 2499967 .close (.split 4074991 (.split 4194271 .close (.invalid false) (.split 4999933 (.split 16842751 .close (.split 29212543 (.split 33554167 .close (.invalid false) .close) (.invalid false) .close) .close) .close (.invalid true))) .close (.invalid true)) (.invalid true)) .close) (.invalid false) .close) (by decide +kernel)
end K19Middle.Frozen13.Tagged5
