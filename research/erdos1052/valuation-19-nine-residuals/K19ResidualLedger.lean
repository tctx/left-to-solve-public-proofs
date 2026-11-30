import K19ChildTargets

/-! Assemble independently proved exclusions without rechecking any
previous search tape when a further residual case closes. -/
namespace Official1783Nineteen
open K19FineTransport

def Clears (d : ℕ) := ∀{P T a e}, Physical P T a e d → False
def pending (done : List ℕ) : List ℕ := (boxes.map Prod.fst).filter fun d=> !done.contains d

theorem third_of_list {done : List ℕ} (closed : ∀d∈done,Clears d)
    (rest : ∀d∈pending done,Clears d) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R3.H3 := by
  apply child3
  intro P T a e d act z hz eq
  by_cases h : d∈done
  · exact closed d h act
  · exact rest d (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨z,hz,eq⟩,by simpa using h⟩) act
#print axioms third_of_list
end Official1783Nineteen
