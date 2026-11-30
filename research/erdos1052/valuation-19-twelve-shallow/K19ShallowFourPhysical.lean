import K19ShallowPhysical518130
import K19ShallowPhysical65739
import K19CoeffShallow312069
import K19CoeffBlocks69686

/-! Four exact valuation-nineteen divisor indices contradict the 1783 balance. -/
namespace K19ShallowCases
open Finset JointSearch JointOuterInventory K19FrozenPrefix K19ShallowGeneral

theorem physical312069 : Rejected 312069 := by
  intro a e P T pr bal c sub edge close
  exact reject_at (d:=312069) (lo:=input312069.low) (hi:=input312069.high)
    K19CoeffShallow.accepted312069 width312069 pr bal c sub edge close

theorem physical69686 : Rejected 69686 := by
  intro a e P T pr bal c sub edge close
  exact reject_at (d:=69686) (lo:=input69686.low) (hi:=input69686.high)
    K19CoeffBlocks69686.checked width69686 pr bal c sub edge close

theorem first_four (d : ℕ) (mem : d∈[65739,69686,312069,518130]) : Rejected d := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact fun h b c s e n=>K19ShallowPhysical.reject65739 h b c s e n
  · exact physical69686
  · exact physical312069
  · exact rejected518130
end K19ShallowCases
#print axioms K19ShallowCases.first_four
