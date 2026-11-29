import K19FourPlacements
import JointListSound

/-! Choosing the four computational placement bits for any admissible realization. -/
namespace K19Middle.Fragments
open JointListKernel Bits Shape Eager
open private JointListKernel.cluster_fits from JointListSound

private theorem extend_fit {I : Input} {W : Realization I} {x : Snapshot}
    {g : List Nat} {s : Bool} (fit : Fits W (toState I x.toBits))
    (all : ∀p∈g,p∈W.X s) :
    Fits W (toState I (store (clusterB I s x.toBits g)).toBits) := by
  rw [restore,cluster_eq]
  exact JointListKernel.cluster_fits g fit all

theorem actual_placement {I : Input} (W : Realization I) (g h j k : List Nat)
    (start : Fits W (empty I.pool))
    (assigned : ∀l∈[g,h,j,k],∃s,∀p∈l,p∈W.X s) :
    ∃a b c d : Bool, Fits W (toState I (placed I [g,h,j,k] [a,b,c,d]).toBits) := by
  obtain ⟨a,ha⟩ := assigned g (by simp)
  obtain ⟨b,hb⟩ := assigned h (by simp)
  obtain ⟨c,hc⟩ := assigned j (by simp)
  obtain ⟨d,hd⟩ := assigned k (by simp)
  have init : Fits W (toState I (store (initial I)).toBits) := by
    simpa only [restore,initial_eq] using start
  exact ⟨a,b,c,d,extend_fit (extend_fit (extend_fit (extend_fit init ha) hb) hc) hd⟩

#print axioms actual_placement
end K19Middle.Fragments
