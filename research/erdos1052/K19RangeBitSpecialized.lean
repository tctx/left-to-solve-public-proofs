import K19RangeNameValues
import K19RangeBitSound

namespace K19RangeBitSpecialized
open JointListKernel K19Middle K19Middle.Bits K19Middle.Eager K19Middle.Frozen13 K19RangeBitLookup
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem accepted {I : Input} (hp : I.pool=K19FrozenPrefix.pool) (ct : I.cutoff=10000000000000)
    (den : 0<I.capD) (more : I.capD≤I.capN) {children rows groups t}
    (ok : K19RangeBitKernel.check mask children rows Coefficient.tree Indexed.table I K19CoeffResidual13.start groups t=true) :
    K19SelfRangeKernel.check children rows (K19Mixed.rootVerify I) I (empty I.pool) groups t=true := by
  have ls : K19Coefficient.items Coefficient.shape=I.pool :=
    Coefficient.labels.trans (hp.trans K19CoeffResidual13.pools).symm
  have valid : IndexedCollision.agrees Indexed.table I.pool=true :=
    (hp.trans K19CoeffResidual13.pools).symm ▸ Indexed.valid
  have bits (p : Nat) (l : Label) (hl : l∈I.pool) : (mask p).testBit l.index=(l.value==p) := by
    apply K19RangeBitKernel.singleton_bit (I:=I) (name:=name) (loc:=loc) p hl
    · intro a ha
      exact beq_iff_eq.mp (List.all_eq_true.mp K19RangeNameValues.valid a (hp ▸ ha))
    · intro a ha
      exact beq_iff_eq.mp (List.all_eq_true.mp valid a ha)
  have initial : K19CoeffResidual13.start=K19PureResidual.initial I.pool := by
    rw [hp,K19CoeffResidual13.start_eq]
  have root := K19PureResidual.starting I
  rw [←initial] at root
  have ht : 2≤I.cutoff := by rw [ct]; decide
  have terminal (x : Snapshot) (k : JointListKernel.Trace) (pass : K19CoeffResidual.run Coefficient.tree Indexed.table I x k=true) :
      K19Mixed.rootVerify I (toState I x.toBits) k=true := by
    apply K19CoeffResidual.run_sound I Coefficient.shape Indexed.table ls valid ht den more x k
    rwa [show I.cutoff=Frozen13.I.cutoff from ct,Coefficient.annotated]
  exact root ▸ K19RangeBitKernel.checked bits terminal t ok

#print axioms accepted
end K19RangeBitSpecialized
