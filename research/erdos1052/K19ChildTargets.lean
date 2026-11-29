import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R3
import K19PhysicalRegistry
namespace Official1783Nineteen
open Finset JointSearch K19Middle

private theorem from_products {a e d : ℕ} {P T : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (core : ({3,5,19,7,223,1783,31,991,4111} : Finset ℕ) ⊆ P)
    (sub : T⊆P) (edge : ∀p∈P,∀q∈P,q∣p+1 → (p∈T ↔ q∈T)) (dl : 1≤d) (du : d≤524288)
    (windows : let R := (257:ℚ)^d / 2^(Nat.log2 (257^d))
               let M := ∏p∈T,((p:ℚ)+1)/(p:ℚ)
               let N := ∏p∈P\T,((p:ℚ)+1)/(p:ℚ)
               2/R-radius<M ∧ M<2/R+radius ∧ R-radius<N ∧ N<R+radius) : Physical P T a e d := by
  obtain ⟨mlo,mhi,nlo,nhi⟩ := windows
  have pos : ∀p∈P,0<p := fun p h=>(pr p h).1.pos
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
  exact ⟨pr,balance,core,sub,edge,dl,du,pair⟩

theorem child2 (u : Rejects LiteralKeys.keys11) (v : Rejects LiteralKeys.keys13) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R3.H2 := by
  intro a e P T d pr bal core sub edge dl du index window
  exact bulk (from_products pr bal core sub edge dl du window) index u v
#print axioms child2

theorem child3 (u : FineRejects) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R3.H3 := by
  intro a e P T d pr bal core sub edge dl du index window
  exact residual (from_products pr bal core sub edge dl du window) index u
#print axioms child3
end Official1783Nineteen
