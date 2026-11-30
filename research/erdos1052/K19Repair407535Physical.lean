import K19ProjectedPhysical
import K19Repair407535Blocks
import K19Prime407Masks
import K19SharpShallowCap

namespace K19Repair407535
open JointSearch Official1783Nineteen JointListKernel JointOuterInventory K19FrozenPrefix
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000
theorem excluded {P T : Finset ℕ} {a e : ℕ} (act : Physical P T a e 407535) : False := by
  refine projected_reject (I:=input) act (by decide) (by decide) K19SharpShallowCap.smooth_10000000000000
    ?_ JointListed1783.children JointSearch.Arm1783.edge_prime ?_ ?_ (by decide +kernel) trace accepted
  · change ∀p∈P,p≤10000000000000 → p∈pool.map Label.value
    rw [K19ShallowMask.pool_eq,JointListed1783.projected10000000000000]
    simpa only [JointSearch.Arm1783.cutPool,JointSearch.Arm1783.pool_eq,atCut] using
      balance_coverage .present1783 act.primes act.balance act.required
        (show 10000000000000≤(data .present1783).T by decide)
  · intro X inside down v l member here hit
    exact K19Prime407Masks.above_sound inside down member here hit
  · intro X Y inside down uniq v l member hv hp hit
    exact K19Prime407Masks.clash_sound inside down uniq member hv hp hit
#print axioms excluded
end K19Repair407535
