import K19CandidateAdapter
import K19Middle8Semantic

/-! Suffices to handle 1,095 residual divisor indices in the exact desk target. -/
namespace Official1783Nineteen
open Finset JointSearch

def MiddleWindow (P : Finset ℕ) := ∃T⊆P,
  (∀p∈P,∀q∈P,q∣p+1 → (p∈T ↔ q∈T)) ∧
  ∃d∈K19Middle.Cut8.remaining, 0<d ∧ d≤524288 ∧ ∀s : Bool,
    let center := if s then 2/ratio d else ratio d;
    center-radius<euler (fibreSide P T s) ∧ euler (fibreSide P T s)<center+radius

theorem first_cut {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (core : JointOuterInventory.mandatoryCore .present1783 ⊆ P) (win : CandidateWindow P) :
    MiddleWindow P := by
  obtain ⟨T,sub,edge,d,_,lo,hi,near⟩ := win
  refine ⟨T,sub,edge,d,?_,lo,hi,near⟩
  apply K19Middle.Cut8.actual_partition (F:=fibreSide P T) pr bal core _ _ _ _ lo hi _
  · intro s
    cases s <;> simp [fibreSide,sdiff_subset,sub]
  · intro s
    cases s
    · exact sdiff_disjoint
    · exact disjoint_sdiff
  · intro p hp
    by_cases ht : p∈T
    · exact ⟨true,ht⟩
    · exact ⟨false,mem_sdiff.mpr ⟨hp,ht⟩⟩
  · intro s p hp q hq hd
    cases s
    · exact mem_sdiff.mpr ⟨hq,fun ht=>(mem_sdiff.mp hp).2 ((edge p (mem_sdiff.mp hp).1 q hq hd).mpr ht)⟩
    · exact (edge p (sub hp) q hq hd).mp hp
  · intro s
    have h := near s
    have rad : radius≤JointSearch.radius := by norm_num [radius,JointSearch.radius]
    cases s <;> simp only [Bool.false_eq_true,if_false,if_true] at h ⊢ <;>
      exact ⟨(sub_le_sub_left rad _).trans_lt h.1,h.2.trans_le (add_le_add (le_refl _) rad)⟩

theorem of_no_middle (kill : ∀{a e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) →
      (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p) →
      JointOuterInventory.mandatoryCore .present1783⊆P → ¬MiddleWindow P) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2.H2 := by
  apply of_no_candidate
  intro a e P pr bal core win
  exact kill pr bal core (first_cut pr bal core win)

#print axioms of_no_middle
end Official1783Nineteen
