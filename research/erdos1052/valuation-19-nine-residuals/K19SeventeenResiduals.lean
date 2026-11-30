import K19ResidualLedger
import K19ShallowFourPhysical

namespace Official1783Nineteen
def fourClosed : List ℕ := [65739,69686,312069,518130]

theorem actual_four : ∀d∈fourClosed,Clears d := by
  intro d hd P T a e act
  exact K19ShallowCases.first_four d hd act.primes act.balance act.required act.subset act.closure act.near

theorem count_seventeen : (pending fourClosed).length=17 ∧ (pending fourClosed).Nodup := by decide +kernel

theorem third_from_seventeen (rest : ∀d∈pending fourClosed,Clears d) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R3.H3 :=
  third_of_list actual_four rest
#print axioms actual_four
#print axioms count_seventeen
#print axioms third_from_seventeen
end Official1783Nineteen
