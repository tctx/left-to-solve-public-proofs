import K19Direct11Realized
import K19ChildTargets
import K19Short11R2Placement
import K19Whole11R3Placement
import K19Coeff11R8Proof
import K19Whole11R15Placement
import K19Paired11R1PackedPlacement

namespace ConcreteFrozen11
open Official1783Nineteen K19Middle K19Middle.Frozen11
def number (a b c d : Bool) : Nat :=
  (if a then 8 else 0)+(if b then 4 else 0)+(if c then 2 else 0)+(if d then 1 else 0)
def remainingPlacements : List Nat := [0,4,5,6,7,9,10,11,12,13]

theorem ten_suffice (rest : ∀ a b c d, number a b c d ∈ remainingPlacements → Placement a b c d) :
    Rejects LiteralKeys.keys11 := by
  apply reject
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d
  · exact rest _ _ _ _ (by decide)
  · exact Or.inr Paired1.placements.1
  · exact Or.inl Short2.placed_root
  · exact Or.inr Whole3.placed_root
  · exact rest _ _ _ _ (by decide)
  · exact rest _ _ _ _ (by decide)
  · exact rest _ _ _ _ (by decide)
  · exact rest _ _ _ _ (by decide)
  · exact Or.inl Coeff8.node0
  · exact rest _ _ _ _ (by decide)
  · exact rest _ _ _ _ (by decide)
  · exact rest _ _ _ _ (by decide)
  · exact rest _ _ _ _ (by decide)
  · exact rest _ _ _ _ (by decide)
  · exact Or.inr Paired1.placements.2
  · exact Or.inr Whole15.placed_root

theorem registered_from_ten
    (rest : ∀ a b c d, number a b c d ∈ remainingPlacements → Placement a b c d)
    (cut13 : Rejects LiteralKeys.keys13) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R3.H2 :=
  child2 (ten_suffice rest) cut13
#print axioms ten_suffice
#print axioms registered_from_ten
end ConcreteFrozen11
