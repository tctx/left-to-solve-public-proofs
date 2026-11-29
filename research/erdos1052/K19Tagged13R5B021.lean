import K19Tagged13R5States
import K19TaggedNoHash
namespace K19Middle.Frozen13.Tagged5
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node1000 : Closed I LiteralKeys.keys13 state1000 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node1001 : Closed I LiteralKeys.keys13 state1001 :=
  TaggedList.closed 8 _ _ _ (.invalid true) (by decide +kernel)
theorem node1002 : Closed I LiteralKeys.keys13 state1002 :=
  TaggedList.closed 8 _ _ _ (.split 528391 .close (.split 1048573 (.split 2029567 (.split 2113567 .close .close (.split 2499967 .close .close (.invalid true))) (.split 2113567 .close .close (.split 2499967 .close (.split 4194271 .close (.invalid false) (.split 4999933 (.split 16777183 (.split 16842751 .close .close .close) (.invalid false) (.split 16842751 .close .close .close)) .close (.invalid true))) (.invalid true))) (.invalid true)) (.invalid false) .close) .close) (by decide +kernel)
theorem node1039 : Closed I LiteralKeys.keys13 state1039 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node1042 : Closed I LiteralKeys.keys13 state1042 :=
  TaggedList.closed 8 _ _ _ (.split 528391 .close (.split 2029567 (.split 2113567 .close .close (.split 2499967 .close .close (.invalid true))) (.split 2113567 .close .close (.split 2499967 .close (.split 4194271 .close (.invalid false) (.split 4999933 (.split 16842751 .close .close .close) .close (.invalid true))) (.invalid true))) (.invalid true)) .close) (by decide +kernel)
theorem node1073 : Closed I LiteralKeys.keys13 state1073 :=
  TaggedList.closed 8 _ _ _ (.split 2113567 .close .close (.split 2499967 .close (.split 4074991 .close (.split 4194271 .close (.invalid false) (.split 4999933 .close (.split 16777183 .close (.split 16842751 .close .close .close) (.invalid true)) (.invalid true))) (.invalid true)) (.invalid true))) (by decide +kernel)
theorem node1095 : Closed I LiteralKeys.keys13 state1095 :=
  TaggedList.closed 8 _ _ _ (.split 2113567 .close .close (.split 2499967 .close (.split 4194271 .close (.invalid false) (.split 4999933 (.split 16777183 (.split 16842751 .close .close .close) .close (.invalid true)) .close (.invalid true))) (.invalid true))) (by decide +kernel)
theorem node1114 : Closed I LiteralKeys.keys13 state1114 :=
  TaggedList.closed 8 _ _ _ (.invalid true) (by decide +kernel)
end K19Middle.Frozen13.Tagged5
