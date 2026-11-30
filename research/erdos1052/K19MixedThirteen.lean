import K19JoinedBulk
import K19Short13R0Placement
import K19Coeff13R1Proof
import K19Short13R2Placement
import K19Paired13R3PackedPlacement
import K19Paired13R4Placement
import K19Tagged13R5Proof
import K19Paired13R6PackedPlacement
import K19Short13R7Placement
import K19Whole13R8PackedPlacement
import K19Whole13R10PackedPlacement
import K19Whole13R13PackedPlacement
import K19Whole13R14PackedPlacement
import K19Short13R15Placement
namespace Official1783Nineteen.Shallow
open K19Middle K19Middle.Frozen13
set_option maxRecDepth 200000 in
theorem all_thirteen : Certificates13 := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d
  · exact Or.inl Short0.placed_root
  · exact Or.inl Coeff1.node0
  · exact Or.inl Short2.placed_root
  · exact Or.inr Paired3.placements.1
  · exact Or.inr Paired4.placements.1
  · exact Or.inl Tagged5.node0
  · exact Or.inr Paired6.placements.1
  · exact Or.inl Short7.placed_root
  · exact Or.inr Whole8.placed_root
  · exact Or.inr Paired6.placements.2
  · exact Or.inr Whole10.placed_root
  · exact Or.inr Paired4.placements.2
  · exact Or.inr Paired3.placements.2
  · exact Or.inr Whole13.placed_root
  · exact Or.inr Whole14.placed_root
  · exact Or.inl Short15.placed_root
theorem thirteen : Rejects LiteralKeys.keys13 := reject13 all_thirteen
#print axioms thirteen
end Official1783Nineteen.Shallow
