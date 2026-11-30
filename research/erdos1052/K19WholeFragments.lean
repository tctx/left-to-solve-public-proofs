import K19WholeTraceKernel
namespace K19WholeTrace
open JointListKernel K19Middle K19Middle.Bits K19Middle.Eager K19Middle.Fragments

def Checked (I : Input) (ks : Keys) (tree : K19Coefficient.Tree)
    (idx : IndexedCollision.Index) (x : Snapshot) :=
  ∃ t : Trace, run I ks tree idx x t=true

theorem join {I : Input} {ks : Keys} {tree : K19Coefficient.Tree}
    {idx : IndexedCollision.Index} (x : Snapshot) (v : Nat)
    (absent : Checked I ks tree idx (next I x v none))
    (left : Checked I ks tree idx (next I x v (some false)))
    (right : Checked I ks tree idx (next I x v (some true))) :
    Checked I ks tree idx x := by
  obtain ⟨a,ha⟩ := absent
  obtain ⟨b,hb⟩ := left
  obtain ⟨c,hc⟩ := right
  exact ⟨.split v a b c, by simp only [run,ha,hb,hc,Bool.and_self]⟩

#print axioms join
end K19WholeTrace
