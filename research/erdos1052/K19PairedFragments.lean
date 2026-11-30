import K19PairedKernel
import K19WholeFragments

namespace K19Paired
open JointListKernel K19Middle K19Middle.Eager K19Middle.Fragments

def Certified (I : Input) (ks : Keys) (tree : K19Coefficient.Tree)
    (idx : IndexedCollision.Index) (x : Snapshot) :=
  ∃tr, paired I ks tree idx x tr=true

theorem join {I : Input} {ks : Keys} {tree : K19Coefficient.Tree} {idx : IndexedCollision.Index}
    (x : Snapshot) (v : Nat)
    (absent : Certified I ks tree idx (next I x v none))
    (left : Certified I ks tree idx (next I x v (some false)))
    (right : Certified I ks tree idx (next I x v (some true))) : Certified I ks tree idx x := by
  obtain ⟨a,ha⟩ := absent
  obtain ⟨b,hb⟩ := left
  obtain ⟨c,hc⟩ := right
  exact ⟨.split v a b c,by simp only [paired,ha,hb,hc,Bool.and_self]⟩

theorem both {I : Input} {ks : Keys} {tree : K19Coefficient.Tree} {idx : IndexedCollision.Index}
    {x : Snapshot} (h : Certified I ks tree idx x) :
    K19WholeTrace.Checked I ks tree idx x ∧ K19WholeTrace.Checked I ks tree idx (swap x) := by
  obtain ⟨tr,ok⟩ := h
  obtain ⟨a,b⟩ := accepted tr x ok
  exact ⟨⟨tr,a⟩,⟨mirror tr,b⟩⟩

#print axioms both
end K19Paired
