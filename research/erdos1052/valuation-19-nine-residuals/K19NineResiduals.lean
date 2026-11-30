import K19ResidualLedger
import K19ShallowPhysicalSuite

namespace Official1783Nineteen
theorem actual_twelve : ∀d∈K19ShallowCases.shallowIndices,Clears d := by
  intro d hd P T a e act
  exact K19ShallowCases.shallow_complete d hd act.primes act.balance act.required act.subset act.closure act.near

theorem nine_indices : pending K19ShallowCases.shallowIndices =
    [78904,160155,235566,237183,264910,311705,325146,407535,433777] := by decide +kernel

theorem count_nine : (pending K19ShallowCases.shallowIndices).length=9 ∧
    (pending K19ShallowCases.shallowIndices).Nodup := by decide +kernel

theorem third_from_nine (rest : ∀d∈pending K19ShallowCases.shallowIndices,Clears d) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R3.H3 :=
  third_of_list actual_twelve rest
#print axioms actual_twelve
#print axioms nine_indices
#print axioms count_nine
#print axioms third_from_nine
end Official1783Nineteen
