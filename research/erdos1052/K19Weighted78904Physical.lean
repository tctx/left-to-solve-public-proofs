import K19WeightedPhysicalBridge
import K19Weighted78904Bounded
import K19Weighted78904Masks

namespace K19Weighted78904
open JointSearch Official1783Nineteen JointListKernel JointOuterInventory K19FrozenPrefix
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000
theorem excluded {P T : Finset ℕ} {a e : ℕ} (act : Physical P T a e 78904) : False := by
  refine weighted_projected_reject (I:=input) K19MergeWeightTable.rows78904 K19MergeWeightTable.ok78904 act (by decide) (by decide) ?_
    ?_ JointListed1783.children Arm1783.edge_prime ?_ ?_ (by decide +kernel) trace K19Weighted78904Bounded.accepted
  · intro L prime large shape
    exact (K19PrimeSmoothRange.prime_bound (by decide : 2≤10000000000000) prime large shape).trans
      (by decide +kernel)
  · change ∀p∈P,p≤10000000000000 → p∈pool.map Label.value
    rw [K19ShallowMask.pool_eq,JointListed1783.projected10000000000000]
    simpa only [Arm1783.cutPool,Arm1783.pool_eq,atCut] using
      balance_coverage .present1783 act.primes act.balance act.required
        (show 10000000000000≤(data .present1783).T by decide)
  · intro X inside down v l member here hit
    exact K19Weighted78904Masks.above_sound inside down member here hit
  · intro X Y inside down uniq v l member hv hp hit
    exact K19Weighted78904Masks.clash_sound inside down uniq member hv hp hit
#print axioms excluded
end K19Weighted78904
