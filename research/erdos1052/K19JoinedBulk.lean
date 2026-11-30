import K19JoinedEleven
import K19PhysicalMixedCut
import K19ShallowRealized
import K19ShallowBoth
import K19MiddleRowsComplete
import K19ChildTargets
import K19Index11
import K19Index13
namespace Official1783Nineteen.Shallow
open JointSearch JointListKernel K19Middle K19Middle.Fragments
open private Official1783Nineteen.Shallow.pref Official1783Nineteen.Shallow.common Official1783Nineteen.Shallow.projection11 from K19ShallowBoth

def Certificates13 := ∀a b c d : Bool,
  Closed Frozen13.I LiteralKeys.keys13 (Frozen13.rootState [a,b,c,d]) ∨
  ∃tr, K19WholeTrace.run Frozen13.I LiteralKeys.keys13 Frozen13.Coefficient.tree Frozen13.Indexed.table
       (Frozen13.rootState [a,b,c,d]) tr=true

theorem reject13 (cert : Certificates13) : Rejects LiteralKeys.keys13 := by
  refine physical_mixed_cut (I:=Frozen13.I) ?_ Frozen13.Coefficient.shape Frozen13.Indexed.table
    Frozen13.Coefficient.labels Frozen13.Indexed.valid (by decide) (by decide) (by decide) JointClosedCut.smooth_10000000000000 ?_
  · intro P T a e d act
    refine shallow_realized (I:=Frozen13.I) K19MiddleRows.aboveOK K19MiddleRows.clashOK
      (by decide) (by decide) (by decide) JointClosedCut.smooth_10000000000000 ?_ ?_ ?_ ?_ act
    · exact JointListed1783.projected10000000000000
    · exact fun _ h=>Official1783Nineteen.Shallow.common ▸ h
    · exact fun _ _ h=>K19MaskProjection.hit_trim 1240 Frozen13.above (Shared.bigLabels _ h)
    · exact fun _ _ h=>K19MaskProjection.hit_trim 1240 Frozen13.clash (Shared.bigLabels _ h)
  · intro a b c d
    rw [Frozen13.Coefficient.annotated]
    exact cert a b c d

theorem children_bulk (small : Certificates11) (large : Certificates13) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R3.H2 :=
  Official1783Nineteen.child2 (reject11 small) (reject13 large)
#print axioms children_bulk
end Official1783Nineteen.Shallow
