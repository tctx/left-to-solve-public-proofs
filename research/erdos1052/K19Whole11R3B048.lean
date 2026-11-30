import K19Whole11R3States
namespace K19Middle.Frozen11.Whole3
open JointListKernel Bits Eager Fragments
set_option maxRecDepth 90000
set_option maxHeartbeats 0
theorem node6810 : K19WholeTrace.Checked I LiteralKeys.keys11 Coefficient.tree Indexed.table state6810 :=
  ⟨.close, by decide +kernel⟩
theorem node6811 : K19WholeTrace.Checked I LiteralKeys.keys11 Coefficient.tree Indexed.table state6811 :=
  ⟨.lower, by decide +kernel⟩
theorem node6812 : K19WholeTrace.Checked I LiteralKeys.keys11 Coefficient.tree Indexed.table state6812 :=
  ⟨(.invalid true), by decide +kernel⟩
theorem node6813 : K19WholeTrace.Checked I LiteralKeys.keys11 Coefficient.tree Indexed.table state6813 :=
  ⟨(.invalid false), by decide +kernel⟩
theorem node6814 : K19WholeTrace.Checked I LiteralKeys.keys11 Coefficient.tree Indexed.table state6814 :=
  ⟨(.split 16381 (.split 16447 .close .lower .lower) (.invalid false) .lower), by decide +kernel⟩
theorem node6821 : K19WholeTrace.Checked I LiteralKeys.keys11 Coefficient.tree Indexed.table state6821 :=
  ⟨(.invalid false), by decide +kernel⟩
theorem node6825 : K19WholeTrace.Checked I LiteralKeys.keys11 Coefficient.tree Indexed.table state6825 :=
  ⟨.upper, by decide +kernel⟩
theorem node6827 : K19WholeTrace.Checked I LiteralKeys.keys11 Coefficient.tree Indexed.table state6827 :=
  ⟨.upper, by decide +kernel⟩
end K19Middle.Frozen11.Whole3
