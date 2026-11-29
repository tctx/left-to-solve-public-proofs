import Official1783Nineteen
import K19Mandatory1783
import JointScreensAudit

/-! Restrict the official 1783 valuation-19 window to the 3,185 compulsory
support placements surviving the kernel-checked finite scan. -/
namespace Official1783Nineteen
open Finset JointSearch

def CandidateWindow (P : Finset ℕ) : Prop :=
  ∃ T⊆P, (∀p∈P,∀q∈P,q∣p+1 → (p∈T ↔ q∈T)) ∧
    ∃ d∈K19Mandatory.candidates, 0<d ∧ d≤524288 ∧ ∀s : Bool,
      let center := if s then 2/ratio d else ratio d;
      center-radius < euler (fibreSide P T s) ∧ euler (fibreSide P T s) < center+radius

private theorem mandatory_placements {P T : Finset ℕ}
    (core : JointOuterInventory.mandatoryCore .present1783⊆P)
    (edge : ∀p∈P,∀q∈P,q∣p+1 → (p∈T ↔ q∈T)) :
    ∀g∈K19Mandatory.groups,∃s,∀p∈g,p∈fibreSide P T s := by
  have complete : ∀g∈K19Mandatory.groups,linked g=true ∧
      ∀p∈g,p∈JointOuterInventory.mandatoryCore .present1783 ∧ p≤5000 := by decide +kernel
  intro g hg
  obtain ⟨s,h⟩ := component_assignment 5000 (complete g hg).1
      (fun p hp=>⟨core ((complete g hg).2 p hp).1,((complete g hg).2 p hp).2⟩) edge
  exact ⟨s,fun p hp=>(mem_filter.mp (h p hp)).1⟩

set_option maxHeartbeats 3000000 in
theorem restrict_window {P : Finset ℕ} (pos : ∀p∈P,0<p)
    (core : JointOuterInventory.mandatoryCore .present1783⊆P) (win : Window P) :
    CandidateWindow P := by
  obtain ⟨T,sub,edge,d,dl,du,mlo,mhi,nlo,nhi⟩ := win
  have mass {F : Finset ℕ} (inc : F⊆P) : euler F=∏p∈F,((p:ℚ)+1)/(p:ℚ) := by
    apply prod_congr rfl
    intro p hp
    dsimp [JointClosedCut.mass]
    field_simp [show (p:ℚ)≠0 by exact_mod_cast (pos p (inc hp)).ne']
  have pair : ∀s : Bool, let center := if s then 2/ratio d else ratio d;
                           center-radius < euler (fibreSide P T s) ∧ euler (fibreSide P T s) < center+radius := by
    intro s
    cases s
    · simpa only [fibreSide, Bool.false_eq_true,if_false,ratio,Nat.cast_pow,Nat.cast_ofNat,
        mass (sdiff_subset : P\T⊆P)] using And.intro nlo nhi
    · simpa only [fibreSide,if_true,ratio,Nat.cast_pow,Nat.cast_ofNat,mass sub] using And.intro mlo mhi
  have rad : radius ≤ JointSearch.radius := by norm_num [radius,JointSearch.radius]
  have mem := K19Mandatory.assignment_mem (X:=fibreSide P T) dl du (mandatory_placements core edge)
    ((pair false).2.trans_le (add_le_add (le_refl _) rad))
    ((pair true).2.trans_le (add_le_add (le_refl _) rad))
  exact ⟨T,sub,edge,d,mem,dl,du,pair⟩

theorem of_no_candidate (kill : ∀{a e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) →
      (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p) →
      JointOuterInventory.mandatoryCore .present1783⊆P → ¬CandidateWindow P) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2.H2 := by
  apply of_no_window (fun _ lo hi => K19Mandatory.interior lo hi)
  intro a e P pr bal core win
  exact kill pr bal core (restrict_window (fun p hp=>(pr p hp).1.pos) core win)

#print axioms of_no_candidate
end Official1783Nineteen
