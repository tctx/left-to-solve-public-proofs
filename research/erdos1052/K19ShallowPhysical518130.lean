import K19ShallowGeneral
import K19Frozen518130

/-! Eliminate the twelve shallow divisor indices from the valuation-nineteen physical window. -/
namespace K19ShallowCases
open Finset JointSearch JointOuterInventory K19FrozenPrefix K19ShallowGeneral
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

def Rejected (d : ℕ) : Prop := ∀{a e : ℕ} {P T : Finset ℕ},
    (∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) →
    (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p) →
    mandatoryCore .present1783⊆P → T⊆P →
    (∀p∈P,∀q∈P,q∣p+1 → (p∈T ↔ q∈T)) →
    (∀s:Bool, let center := if s then 2/ratio d else ratio d;
      center-tolerance < euler (fibreSide P T s) ∧ euler (fibreSide P T s) < center+tolerance) → False

theorem width65739 : good 65739 input65739.low input65739.high=true := by decide +kernel
theorem width67036 : good 67036 input67036.low input67036.high=true := by decide +kernel
theorem width69686 : good 69686 input69686.low input69686.high=true := by decide +kernel
theorem width97999 : good 97999 input97999.low input97999.high=true := by decide +kernel
theorem width209759 : good 209759 input209759.low input209759.high=true := by decide +kernel
theorem width215528 : good 215528 input215528.low input215528.high=true := by decide +kernel
theorem width270244 : good 270244 input270244.low input270244.high=true := by decide +kernel
theorem width300477 : good 300477 input300477.low input300477.high=true := by decide +kernel
theorem width312069 : good 312069 input312069.low input312069.high=true := by decide +kernel
theorem width313803 : good 313803 input313803.low input313803.high=true := by decide +kernel
theorem width488928 : good 488928 input488928.low input488928.high=true := by decide +kernel
theorem width518130 : good 518130 input518130.low input518130.high=true := by decide +kernel

#print axioms width518130

theorem rejected518130 : Rejected 518130 := by
  intro a e P T pr bal mandatory sub closure near
  exact reject_at (d:=518130) (lo:=input518130.low) (hi:=input518130.high)
    accepted518130 width518130 pr bal mandatory sub closure near

end K19ShallowCases
#print axioms K19ShallowCases.rejected518130
