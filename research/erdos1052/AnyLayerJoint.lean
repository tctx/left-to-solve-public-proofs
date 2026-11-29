import RepeatedBaseJoint
import JointIndexFilter

/-! General form of the joint mass window for any repeated layer and any
rational radius meeting the endpoint and error inequalities. Derived from
RepeatedSource257.joint_of_layer_ten. -/
namespace RepeatedSource257
open Finset RepeatedDyadicTransfer
theorem joint_of_layer {t a u : ℕ} {δ : ℚ} {P : Finset ℕ} (ht : 0<t) (hu : Odd u)
    (rad : 0<δ ∧ δ≤1)
    (hs : 0<1/(257:ℚ)^t ∧ 1/(257:ℚ)^t≤δ/16)
    (xs : 0<1/(2:ℚ)^a ∧ 1/(2:ℚ)^a≤δ/16)
    (ys : 0<1/(257:ℚ)^(t*u) ∧ 1/(257:ℚ)^(t*u)≤δ/16)
    (guard : ∀d:ℕ, 1≤d → d≤t → 1+δ<JointSearch.ratio d ∧ JointSearch.ratio d<2-δ)
    (hP : ∀ w∈P,w.Prime ∧ w≠2 ∧ w≠257)
    (bal : (2^a+1)*(1+257^(t*u))*(∏w∈P,(w+1))
      =2^(a+1)*257^(t*u)*(∏w∈P,w)) :
    ∃ T⊆P, (∀p∈P,∀q∈P,q∣p+1 → (p∈T ↔ q∈T)) ∧
    ∃ D : ℕ, 1≤D ∧ D≤t ∧
      let R := (257:ℚ)^D / 2^(Nat.log2 (257^D))
      let M := ∏p∈T,((p:ℚ)+1)/(p:ℚ)
      let N := ∏p∈P\T,((p:ℚ)+1)/(p:ℚ)
      2/R-δ<M ∧ M<2/R+δ ∧ R-δ<N ∧ N<R+δ := by
  classical
  let F := (257^t+1)/2
  let T := descendants P F
  let M := ∏p∈T,((p:ℚ)+1)/(p:ℚ)
  let N := ∏p∈P\T,((p:ℚ)+1)/(p:ℚ)
  let S := ∑p∈T,(p+1).factorization 2
  let C := ∑p∈T,(p+1).factorization 257
  let x := 1/(2:ℚ)^a
  let y := 1/(257:ℚ)^(t*u)
  let h := 1/(257:ℚ)^t
  have sub : T⊆P := filter_subset _ _
  obtain ⟨_,_,_,_,dv⟩ := base_source ht hu
  refine ⟨T,sub,(fun _ hp _ hq edge => edge_iff hP bal dv hp hq edge),?_⟩
  obtain ⟨_,sp,ident⟩ := base_identity hP bal ht hu rfl
  change (1+h)*M*(257:ℚ)^t=2^(S+1)*257^C at ident
  obtain ⟨m1,n1,total⟩ := full_mass sub hP bal
  change 1≤M at m1
  change 1≤N at n1
  change M*N*(1+x)*(1+y)=2 at total
  have mn : 0≤M*N := mul_nonneg (by linarith only [m1]) (by linarith only [n1])
  have mup : M*N≤2 := by
    calc
      _ ≤ M*N*(1+x) := le_mul_of_one_le_right mn (by linarith only [xs.1])
      _ ≤ M*N*(1+x)*(1+y) := le_mul_of_one_le_right (mul_nonneg mn (by linarith only [xs.1])) (by linarith only [ys.1])
      _ = _ := total
  have m2 : M≤2 := (le_mul_of_one_le_right (by linarith only [m1] : 0≤M) n1).trans mup
  have n2 : N≤2 := (le_mul_of_one_le_left (by linarith only [n1] : 0≤N) m1).trans mup
  obtain ⟨ct,balD⟩ := deficit ⟨hs.1,(by linarith only [hs.2,rad.2])⟩ ⟨m1,m2⟩ sp ident
  let D := t-C
  have dlow : 1≤D := by dsimp [D]; omega
  have dhi : D≤t := Nat.sub_le _ _
  refine ⟨D,dlow,dhi,?_⟩
  let k := Nat.log2 (257^D)
  let R := (257:ℚ)^D/2^k
  have kp : 0<(2:ℚ)^k := by positivity
  have band : 1+δ<R ∧ R<2-δ := by
    simpa only [JointSearch.ratio,R,k,Nat.cast_pow,Nat.cast_ofNat] using guard D dlow dhi
  have Rmul : R * (2:ℚ)^k=257^D := div_mul_cancel₀ _ kp.ne'
  have eq : ((1+h)*M*R)*(2:ℚ)^k=2^(S+1) := by
    rw [mul_assoc ((1+h)*M),Rmul]
    exact balD
  have pair := (normalize ⟨m1,m2⟩ rad hs band eq).2
  exact windows ⟨m1,m2⟩ ⟨by linarith only [n1],n2⟩ rad hs ⟨xs.1.le,xs.2⟩ ⟨ys.1.le,ys.2⟩
    ⟨by linarith only [band.1,rad.1],by linarith only [band.2,rad.1]⟩ pair total


#print axioms joint_of_layer
end RepeatedSource257
