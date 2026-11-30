import K19CoeffResidual
import K19Index13
import K19FrozenPrefixData

/-! Reuse the literal coefficient and collision tables from the middle
1783 sweep on all the shallow fine residuals. -/
namespace K19CoeffResidual13
open JointListKernel K19Middle K19Middle.Eager K19Middle.Frozen13
set_option maxHeartbeats 0
set_option maxRecDepth 250000

theorem pools : K19FrozenPrefix.pool=Frozen13.I.pool := rfl
def start : Snapshot := ⟨[],[],2^1240-1,2^1240-1⟩
theorem start_eq : K19PureResidual.initial K19FrozenPrefix.pool=start := rfl

def check (i : Input) (g : List (List Nat)) (k : JointListKernel.Cover) :=
  K19CoeffResidual.cover Coefficient.tree Indexed.table i start g k

theorem checked (i : Input) (hp : i.pool=K19FrozenPrefix.pool) (ct : i.cutoff=10000000000000)
    (den : 0<i.capD) (more : i.capD≤i.capN) (g : List (List Nat)) (k : JointListKernel.Cover)
    (ok : check i g k=true) : K19BitSearch.cover i K19BitSearch.initial g k=true := by
  have ls : K19Coefficient.items Coefficient.shape=i.pool :=
    Coefficient.labels.trans (hp.trans pools).symm
  have valid : IndexedCollision.agrees Indexed.table i.pool=true :=
    (hp.trans pools).symm ▸ Indexed.valid
  have ht : 2≤i.cutoff := by rw [ct]; decide
  apply K19CoeffResidual.certificate i Coefficient.shape Indexed.table ls valid ht den more g k
  rw [hp,start_eq,show i.cutoff=Frozen13.I.cutoff from ct,Coefficient.annotated]
  exact ok
end K19CoeffResidual13
#print axioms K19CoeffResidual13.checked
