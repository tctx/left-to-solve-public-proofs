import K19Physical11Progress
import K19Paired11R6PackedPlacement
import K19Paired11R4PackedPlacement
import K19Paired11R5PackedPlacement
import K19Whole11R0PackedPlacement
import K19Whole11R7PackedPlacement
import K19Whole11R12PackedPlacement
import K19Whole11R13PackedPlacement

/-! All sixteen compulsory placements exclude the complete physical 10¹¹ cutoff. -/
namespace ConcreteFrozen11
open Official1783Nineteen K19Middle K19Middle.Frozen11
theorem cutoff_complete : Rejects LiteralKeys.keys11 := by
  apply ten_suffice
  intro a b c d h
  cases a <;> cases b <;> cases c <;> cases d
  · exact Or.inr Whole0.placed_root
  · exact False.elim ((by decide : ¬(1 ∈ remainingPlacements)) h)
  · exact False.elim ((by decide : ¬(2 ∈ remainingPlacements)) h)
  · exact False.elim ((by decide : ¬(3 ∈ remainingPlacements)) h)
  · exact Or.inr Paired4.placements.1
  · exact Or.inr Paired5.placements.1
  · exact Or.inr Paired6.placements.1
  · exact Or.inr Whole7.placed_root
  · exact False.elim ((by decide : ¬(8 ∈ remainingPlacements)) h)
  · exact Or.inr Paired6.placements.2
  · exact Or.inr Paired5.placements.2
  · exact Or.inr Paired4.placements.2
  · exact Or.inr Whole12.placed_root
  · exact Or.inr Whole13.placed_root
  · exact False.elim ((by decide : ¬(14 ∈ remainingPlacements)) h)
  · exact False.elim ((by decide : ¬(15 ∈ remainingPlacements)) h)

theorem registered_of_other_cut (cut13 : Rejects LiteralKeys.keys13) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R3.H2 :=
  child2 cutoff_complete cut13
#print axioms cutoff_complete
#print axioms registered_of_other_cut
end ConcreteFrozen11
