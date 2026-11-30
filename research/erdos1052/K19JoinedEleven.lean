import K19MiddleRowsComplete
import K19PhysicalMixedCut
import K19ShallowRealized
import K19ShallowBoth
import K19ChildTargets
import K19Index11
namespace Official1783Nineteen.Shallow
open JointSearch JointListKernel K19Middle K19Middle.Fragments
open private Official1783Nineteen.Shallow.pref Official1783Nineteen.Shallow.common Official1783Nineteen.Shallow.projection11 from K19ShallowBoth

def Certificates11 := ∀a b c d : Bool,
  Closed Frozen11.I LiteralKeys.keys11 (Frozen11.rootState [a,b,c,d]) ∨
  ∃tr, K19WholeTrace.run Frozen11.I LiteralKeys.keys11 Frozen11.Coefficient.tree Frozen11.Indexed.table
       (Frozen11.rootState [a,b,c,d]) tr=true

theorem reject11 (cert : Certificates11) : Rejects LiteralKeys.keys11 := by
  refine physical_mixed_cut (I:=Frozen11.I) ?_ Frozen11.Coefficient.shape Frozen11.Indexed.table
    Frozen11.Coefficient.labels Frozen11.Indexed.valid (by decide) (by decide) (by decide) JointClosedCut.smooth_100000000000 ?_
  · intro P T a e d act
    refine shallow_realized (I:=Frozen11.I) K19MiddleRows.aboveOK K19MiddleRows.clashOK
      (by decide) (by decide) (by decide) JointClosedCut.smooth_100000000000 ?_ ?_ ?_ ?_ act
    · exact Official1783Nineteen.Shallow.projection11
    · intro l h
      change l∈Frozen11.pool at h
      rw [Official1783Nineteen.Shallow.pref] at h
      exact List.mem_of_mem_take h
    · exact fun _ _ h=>Shared.ancestry h
    · exact fun _ _ h=>Shared.conflicts h
  · intro a b c d
    rw [Frozen11.Coefficient.annotated]
    exact cert a b c d

#print axioms reject11
end Official1783Nineteen.Shallow
