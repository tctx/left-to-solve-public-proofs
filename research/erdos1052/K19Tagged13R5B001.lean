import K19Tagged13R5States
import K19TaggedNoHash
namespace K19Middle.Frozen13.Tagged5
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node42 : Closed I LiteralKeys.keys13 state42 :=
  TaggedList.closed 8 _ _ _ (.split 263167 .close (.split 524287 .close .close .close) .close) (by decide +kernel)
theorem node50 : Closed I LiteralKeys.keys13 state50 :=
  TaggedList.closed 8 _ _ _ (.split 524221 .close (.split 524287 .close .close .close) (.invalid true)) (by decide +kernel)
theorem node57 : Closed I LiteralKeys.keys13 state57 :=
  TaggedList.closed 8 _ _ _ (.split 524221 (.split 524287 .close .close (.split 528391 .close (.split 1048573 .close (.invalid false) (.split 2029567 .close (.split 2113567 .close .close .close) (.invalid true))) .close)) (.split 524287 .close .close (.split 528391 (.split 1048573 .close (.invalid false) (.split 2029567 .close (.split 2113567 .close .close .close) (.invalid true))) .close .close)) (.invalid true)) (by decide +kernel)
theorem node91 : Closed I LiteralKeys.keys13 state91 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
theorem node92 : Closed I LiteralKeys.keys13 state92 :=
  TaggedList.closed 8 _ _ _ (.invalid true) (by decide +kernel)
theorem node94 : Closed I LiteralKeys.keys13 state94 :=
  TaggedList.closed 8 _ _ _ (.split 262111 (.split 263167 .close .close (.split 524287 .close .close (.split 528391 .close .close (.split 1048447 .close (.split 1048573 (.split 2029567 .close .close (.invalid true)) (.invalid false) .close) (.invalid true))))) .close (.invalid true)) (by decide +kernel)
theorem node116 : Closed I LiteralKeys.keys13 state116 :=
  TaggedList.closed 8 _ _ _ (.invalid false) (by decide +kernel)
theorem node120 : Closed I LiteralKeys.keys13 state120 :=
  TaggedList.closed 8 _ _ _ .close (by decide +kernel)
end K19Middle.Frozen13.Tagged5
