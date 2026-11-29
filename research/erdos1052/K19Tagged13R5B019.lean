import K19Tagged13R5States
import K19TaggedNoHash
namespace K19Middle.Frozen13.Tagged5
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node865 : Closed I LiteralKeys.keys13 state865 :=
  TaggedList.closed 8 _ _ _ (.invalid false) (by decide +kernel)
theorem node867 : Closed I LiteralKeys.keys13 state867 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node868 : Closed I LiteralKeys.keys13 state868 :=
  TaggedList.closed 8 _ _ _ (.invalid false) (by decide +kernel)
theorem node870 : Closed I LiteralKeys.keys13 state870 :=
  TaggedList.closed 8 _ _ _ (.split 2096893 (.split 2113567 .close .close (.split 2499967 .close .close (.invalid true))) (.invalid false) (.split 2113567 (.split 2499967 .close .close (.invalid true)) (.split 2499967 .close (.split 4074991 (.split 4194271 .close (.invalid false) (.split 4999933 (.split 16842751 .close .close .close) .close (.invalid true))) .close (.invalid true)) (.invalid true)) .close)) (by decide +kernel)
theorem node901 : Closed I LiteralKeys.keys13 state901 :=
  TaggedList.closed 8 _ _ _ (.split 2096893 (.split 2113567 .close .close (.split 2499967 .close (.split 4194271 .close (.invalid false) (.split 4999933 (.split 16842751 .close .close .close) .close (.invalid true))) (.invalid true))) (.invalid false) (.split 2113567 (.split 2499967 .close (.split 4194271 .close (.invalid false) (.split 4999933 (.split 16842751 .close .close .close) .close (.invalid true))) (.invalid true)) .close .close)) (by decide +kernel)
theorem node935 : Closed I LiteralKeys.keys13 state935 :=
  TaggedList.closed 8 _ _ _ (.invalid true) (by decide +kernel)
theorem node936 : Closed I LiteralKeys.keys13 state936 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node937 : Closed I LiteralKeys.keys13 state937 :=
  TaggedList.closed 8 _ _ _ (.invalid false) (by decide +kernel)
end K19Middle.Frozen13.Tagged5
