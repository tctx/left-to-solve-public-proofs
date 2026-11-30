import K19TwentyResiduals
import K19ShallowPhysical518130

/-! Combine the first two physical exclusions on the exact third-child target. -/
namespace Official1783Nineteen
open Finset K19FineTransport

def remainingNineteen : List Nat := remainingTwenty.filter (· != 518130)

theorem count_nineteen : remainingNineteen.length=19 ∧ remainingNineteen.Nodup := by decide +kernel

theorem third_from_nineteen
    (work : ∀{P T a e d}, Physical P T a e d → d∈remainingNineteen → False) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R3.H3 := by
  apply third_from_twenty
  intro P T a e d act hd
  by_cases fixed : d=518130
  · subst d
    exact K19ShallowCases.rejected518130 act.primes act.balance act.required act.subset act.closure act.near
  · exact work act (List.mem_filter.mpr ⟨hd,by simpa using fixed⟩)

#print axioms count_nineteen
#print axioms third_from_nineteen
end Official1783Nineteen
