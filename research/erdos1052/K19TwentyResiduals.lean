import K19ChildTargets
import K19ShallowPhysical65739

/-! Remove the first verified physical residual from the exact proposed third child. -/
namespace Official1783Nineteen
open Finset K19FineTransport

def remainingTwenty : List Nat := (boxes.map Prod.fst).filter (· != 65739)

theorem count_remaining : remainingTwenty.length=20 ∧ remainingTwenty.Nodup := by decide +kernel

theorem no65739 {P T : Finset ℕ} {a e : ℕ} (actual : Physical P T a e 65739) : False :=
  K19ShallowPhysical.reject65739 actual.primes actual.balance actual.required actual.subset
    actual.closure actual.near

theorem twenty_suffice (work : ∀{P T a e d}, Physical P T a e d → d∈remainingTwenty → False) :
    FineRejects := by
  intro P T a e d act z hz eq
  by_cases first : d=65739
  · exact no65739 (first ▸ act)
  · apply work act
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨z,hz,eq⟩,by simpa using first⟩

theorem third_from_twenty (work : ∀{P T a e d}, Physical P T a e d → d∈remainingTwenty → False) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R3.H3 :=
  child3 (twenty_suffice work)

#print axioms count_remaining
#print axioms third_from_twenty
end Official1783Nineteen
