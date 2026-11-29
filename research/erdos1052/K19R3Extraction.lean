import Official1783Nineteen
import K19Mandatory1783

namespace K19R3Extraction
open Finset Official1783Nineteen

private theorem small_error {b n : ℕ} (hb : 2≤b) (hn : 84≤n) :
    0<1/(b:ℚ)^n ∧ 1/(b:ℚ)^n≤radius/16 := by
  have eq : radius/16=1/(2:ℚ)^84 := by norm_num [radius]
  rw [eq]
  have base : (2:ℚ)≤b := by exact_mod_cast hb
  have lower : (2:ℚ)^84≤(b:ℚ)^n :=
    (pow_le_pow_left₀ (by norm_num) base _).trans (pow_le_pow_right₀ (by linarith) hn)
  constructor
  · exact one_div_pos.mpr (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℚ)<2) base) _)
  · exact one_div_le_one_div_of_le (by positivity) lower

private theorem split_1783_residue {e : ℕ} (h : e%1048576=524288) :
    32≤e ∧ e=524288*(2*(e/1048576)+1) := by
  have z := Nat.mod_add_div e 1048576
  rw [h] at z
  constructor
  · calc
      32 ≤ 524288 := by decide
      _ ≤ 524288 + 1048576*(e/1048576) := Nat.le_add_right _ _
      _ = e := z
  · exact z.symm.trans (by ring)

/- Extract the stronger support and the normalized Euler window directly
from ordinary balance, for the valuation-nineteen branch. -/
set_option maxHeartbeats 3000000 in
theorem extract {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (req : Support1783.required⊆P) (ban : ∀q∈Support1783.forbidden,q∉P)
    (ha : 84≤a) (residue : e%1048576=524288) :
    JointOuterInventory.mandatoryCore .present1783⊆P ∧ Window P := by
  let u := 2*(e/1048576)+1
  have hu : Odd u := ⟨e/1048576,rfl⟩
  obtain ⟨e32,eu⟩ := split_1783_residue residue
  change e=524288*u at eu
  have hpr : ∀p∈P,p.Prime ∧ p≠2 := fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩
  obtain ⟨h991,h4111⟩ := Support1783.forced hpr bal (Nat.le_trans (by decide : 24≤84) ha) e32 req ban
  constructor
  · intro p hp
    have unpack : ∀q∈JointOuterInventory.mandatoryCore .present1783,
        q∈Support1783.required ∨ q=991 ∨ q=4111 := by decide +kernel
    rcases unpack p hp with h|rfl|rfl
    · exact req h
    · exact h991
    · exact h4111
  · rw [eu] at bal
    have posu : 0<u := Nat.zero_lt_succ _
    have high : 84≤524288*u := Nat.le_trans (by decide : 84≤524288) (Nat.le_mul_of_pos_right _ posu)
    exact RepeatedSource257.joint_of_layer (t:=524288) (δ:=radius) (P:=P) (a:=a) (u:=u)
      (by decide) hu (by norm_num [radius]) (small_error (b:=257) (n:=524288) (by decide) (by decide))
      (small_error (b:=2) (by decide) ha) (small_error (b:=257) (by decide) high)
      (fun d lo hi=>K19Mandatory.interior lo hi) pr bal

#print axioms extract
end K19R3Extraction
