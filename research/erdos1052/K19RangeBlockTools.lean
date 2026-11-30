import K19RangeBitKernel
namespace K19RangeBitKernel
open JointListKernel K19Middle K19Middle.Eager
variable {mask : Nat → Nat} {children : Nat → List Nat} {rows : Bool → Nat → Option (List Nat × List Nat)}
    {tr : K19Coefficient.Tree} {idx : IndexedCollision.Index} {I : Input} {x : Snapshot}

theorem split_pass {p g a b c}
    (absent : check mask children rows tr idx I (omitLabel mask I x.toBits p) g a=true)
    (left : check mask children rows tr idx I (move mask I x.toBits p false) g b=true)
    (right : check mask children rows tr idx I (move mask I x.toBits p true) g c=true) :
    check mask children rows tr idx I x g (.split p a b c)=true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨absent,left⟩,right⟩

theorem forbid_pass {s p g k} (hi : highHit (I.high s) ((x.toBits.required s).insert p)=true)
    (rest : check mask children rows tr idx I (forbid mask I x.toBits p s) g k=true) :
    check mask children rows tr idx I x g (.forbid s p k)=true := Bool.and_eq_true_iff.mpr ⟨hi,rest⟩

theorem group_pass {g gs l r}
    (left : check mask children rows tr idx I (group mask I x false g) gs l=true)
    (right : check mask children rows tr idx I (group mask I x true g) gs r=true) :
    check mask children rows tr idx I x (g::gs) (.group l r)=true := Bool.and_eq_true_iff.mpr ⟨left,right⟩
#print axioms split_pass
end K19RangeBitKernel
