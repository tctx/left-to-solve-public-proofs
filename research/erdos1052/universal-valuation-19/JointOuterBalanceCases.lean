import JointOuterCaseData
import JointOuterBridge

/-! The supply identity and the three mandatory support sets imply completeness
of the concrete cutoff inventories. -/
namespace JointOuterInventory
open Finset JointOuterSound

def mandatoryCore : Branch → Finset ℕ
  | .split3967 => {3,5,19,607,7,223,31,3967}
  | .split4111 => {3,5,19,607,7,223,31,4111}
  | .present1783 => {3,5,19,7,223,1783,31,991,4111}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem balance_coverage (c : Branch) {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (mandatory : mandatoryCore c⊆P) {T : ℕ} (cap:T≤(data c).T) :
    ∀p∈P,p≤T → p∈atCut c T := by
  have listed : ∀q∈mandatoryCore c,q∈kept (data c) := by cases c <;> decide +kernel
  have owned : ∀q∈(data c).owned,q.Prime ∧ q≠2 ∧ q≠257 ∧ ∃v∈mandatoryCore c,q∣v+1 := by
    cases c <;> decide +kernel
  have thresh : 0<(data c).threshold := by cases c <;> decide +kernel
  have num : 2≤(∏p∈mandatoryCore c,((p:ℚ)+1)/(p:ℚ))*(1+1/((data c).threshold:ℚ)) := by
    cases c <;> decide +kernel
  have lb : (data c).T+1<2^((data c).bmax+1) := by cases c <;> decide +kernel
  have lc : (data c).T+1<257^((data c).cmax+1) := by cases c <;> decide +kernel
  have covers := from_balance (data c) (computed c) pr bal mandatory listed owned thresh num lb lc
  intro p hp le
  exact List.mem_filter.mpr ⟨covers p hp (le.trans cap),decide_eq_true le⟩

#print axioms balance_coverage
end JointOuterInventory
