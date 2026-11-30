import K19Short11R2States
namespace K19Middle.Frozen11.Short2
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node692 : Closed I LiteralKeys.keys11 state692 :=
  Indexed.check _ (.split 524287 .close .close .close) (by decide +kernel)
theorem node696 : Closed I LiteralKeys.keys11 state696 :=
  Indexed.check _ (.split 524287 .close (.split 528391 .close .close (.split 1048573 .close .close (.invalid true))) (.split 528391 .close (.split 2029567 .close (.invalid false) .close) .close)) (by decide +kernel)
theorem node713 : Closed I LiteralKeys.keys11 state713 :=
  Indexed.check _ (.split 528391 .close .close .close) (by decide +kernel)
theorem node718 : Closed I LiteralKeys.keys11 state718 :=
  Indexed.check _ .close (by decide +kernel)
theorem node719 : Closed I LiteralKeys.keys11 state719 :=
  Indexed.check _ (.split 1048447 .close (.split 1048573 .close (.split 2029567 (.split 2113567 .close .close (.split 4074991 (.split 4194271 .close (.invalid false) .close) (.invalid false) (.split 4194271 .close (.invalid false) .close))) (.invalid false) (.split 2113567 (.split 4194271 .close (.invalid false) .close) (.split 4194271 .close (.invalid false) .close) .close)) (.invalid true)) (.invalid true)) (by decide +kernel)
theorem node750 : Closed I LiteralKeys.keys11 state750 :=
  Indexed.check _ (.split 2029567 .close (.invalid false) .close) (by decide +kernel)
theorem node755 : Closed I LiteralKeys.keys11 state755 :=
  Indexed.check _ .close (by decide +kernel)
theorem node757 : Closed I LiteralKeys.keys11 state757 :=
  Indexed.check _ .close (by decide +kernel)
end K19Middle.Frozen11.Short2
