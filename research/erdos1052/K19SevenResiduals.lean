import K19EightResiduals
import K19Repair407535Physical

/-! The checked exclusion at 407535 leaves seven cases in the registered residual child. -/
namespace Official1783Nineteen
theorem third_from_seven
    (rest : ∀d∈[78904,235566,237183,264910,311705,325146,433777],Clears d) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R3.H3 := by
  apply third_from_eight
  intro d hd
  by_cases closed : d=407535
  · subst d
    exact fun h => K19Repair407535.excluded h
  · apply rest d
    simpa only [List.mem_cons, List.not_mem_nil, or_false, closed, false_or] using hd
#print axioms third_from_seven
end Official1783Nineteen
