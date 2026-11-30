import K19PrunedInventory
import K19ShallowForkPhysical
import K19ShallowMask

namespace K19PrunedInventory
open JointSearch Official1783Nineteen JointOuterInventory JointListKernel

theorem physical {P T : Finset ℕ} {a e d : ℕ} (actual : Physical P T a e d) {p : ℕ}
    (mem : p∈P) (small : p≤10000000000000) : p∈values := by
  apply retain
  · rw [K19ShallowMask.pool_eq,JointListed1783.projected10000000000000]
    simpa only [Arm1783.cutPool,Arm1783.pool_eq,atCut] using
      balance_coverage .present1783 actual.primes actual.balance actual.required
        (show 10000000000000≤(data .present1783).T by decide) p mem small
  · exact fun h=>K19ShallowForks.excluded actual h mem
#print axioms physical
end K19PrunedInventory
