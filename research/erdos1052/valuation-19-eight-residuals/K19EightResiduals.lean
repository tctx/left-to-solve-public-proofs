import K19NineResiduals
import K19Repair160155Physical

/-! The checked exclusion at 160155 leaves eight cases in the registered residual child. -/
namespace Official1783Nineteen
theorem third_from_eight
    (rest : ∀d∈[78904,235566,237183,264910,311705,325146,407535,433777],Clears d) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R3.H3 := by
  apply third_from_nine
  intro d hd
  by_cases closed : d=160155
  · subst d
    exact fun h => K19Repair160155.excluded h
  · apply rest d
    rw [nine_indices] at hd
    simpa only [List.mem_cons, List.not_mem_nil, or_false, closed, false_or] using hd
#print axioms third_from_eight
end Official1783Nineteen
