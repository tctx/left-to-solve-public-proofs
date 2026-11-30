import K19WeightedCoeff
import K19CoeffResidual13

namespace K19WeightedFrozen
open JointListKernel K19Middle K19Middle.Eager K19Middle.Frozen13

def check (weight : Nat → Nat) (i : Input) (g : List (List Nat)) (k : JointListKernel.Cover) :=
  K19WeightedCoeff.cover weight Coefficient.tree Indexed.table i K19CoeffResidual13.start g k

theorem checked (weight : Nat → Nat) (i : Input) (hp : i.pool=K19FrozenPrefix.pool)
    (ct : i.cutoff=10000000000000) (den : 0<i.capD) (more : i.capD≤i.capN)
    (g : List (List Nat)) (k : JointListKernel.Cover) (ok : check weight i g k=true) :
    K19WeightedTerminal.rootCover weight i (empty i.pool) g k=true := by
  have ls : K19Coefficient.items Coefficient.shape=i.pool :=
    Coefficient.labels.trans (hp.trans K19CoeffResidual13.pools).symm
  have valid : IndexedCollision.agrees Indexed.table i.pool=true :=
    (hp.trans K19CoeffResidual13.pools).symm ▸ Indexed.valid
  apply K19WeightedCoeff.certificate weight i Coefficient.shape Indexed.table ls valid
    (by rw [ct]; decide) den more g k
  rw [hp,K19CoeffResidual13.start_eq,show i.cutoff=Frozen13.I.cutoff from ct,Coefficient.annotated]
  exact ok
#print axioms checked
end K19WeightedFrozen
