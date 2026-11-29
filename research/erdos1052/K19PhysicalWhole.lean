import K19Physical
import K19WindowExponents
namespace Official1783Nineteen
open Finset JointSearch

theorem whole_window {a e d : ℕ} {P T : Finset ℕ} (act : Physical P T a e d) :
    2-3*radius<euler P ∧ euler P<2 ∧ 80≤a ∧ 10≤e := by
  have endpoints := K19Mandatory.interior act.pos act.upper
  have δ : 0<radius := by norm_num [radius]
  have tiny : radius<1 := by norm_num [radius]
  have hr : 1≤ratio d := by linarith [show 1+radius<ratio d from endpoints.1]
  have rr : ratio d≤2 := by linarith [show ratio d<2-radius from endpoints.2]
  have nearT := act.near true
  have nearN := act.near false
  simp only [fibreSide,if_true,Bool.false_eq_true,if_false] at nearT nearN
  have lower := K19WholeWindow.lower hr rr δ tiny nearT.1 nearN.1
  have joined : euler T*euler (P\T)=euler P := by
    unfold euler
    rw [mul_comm,prod_sdiff act.subset]
  rw [joined] at lower
  have mass {F : Finset ℕ} (inc : F⊆P) : euler F=∏p∈F,((p:ℚ)+1)/(p:ℚ) := by
    apply prod_congr rfl
    intro p hp
    dsimp [JointClosedCut.mass]
    field_simp [show (p:ℚ)≠0 by exact_mod_cast (act.primes p (inc hp)).1.ne_zero]
  have full := RepeatedSource257.full_mass act.subset act.primes act.balance
  have balance : euler P*(1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)=2 := by
    rw [←joined,mass act.subset,mass (sdiff_subset : P\T⊆P)]
    exact full.2.2
  have positive : 0<euler P := by
    have δsmall : radius<1/3 := by norm_num [radius]
    linarith
  have extra : 1<(1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e) := by
    have s : 0<1/(2:ℚ)^a := by positivity
    have t : 0<1/(257:ℚ)^e := by positivity
    nlinarith [mul_pos s t]
  have upper := mul_lt_mul_of_pos_left extra positive
  rw [mul_one,←mul_assoc,balance] at upper
  exact ⟨lower,upper,K19WholeWindow.minimum_exponents positive lower balance⟩
#print axioms whole_window
end Official1783Nineteen
