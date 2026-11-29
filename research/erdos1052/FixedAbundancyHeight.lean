import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace FixedAbundancyHeight
open Finset

private theorem chord (x : ℚ) (lo : 0 ≤ x) (hi : x ≤ 1) (k : ℕ) :
    (1+x)^k ≤ 1+((2:ℚ)^k-1)*x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have powpos : 1 ≤ (2:ℚ)^k := one_le_pow₀ (by norm_num)
    have extra := mul_nonneg (sub_nonneg.mpr powpos) (mul_nonneg lo (sub_nonneg.mpr hi))
    rw [pow_succ,pow_succ]
    have step := mul_le_mul_of_nonneg_right ih (by linarith : 0≤1+x)
    nlinarith

private def mass (P : Finset ℕ) : ℚ := ∏ q ∈ P, (1+1/(q:ℚ))

private theorem smallest {P : Finset ℕ} (hne : P.Nonempty)
    (pos : ∀ q∈P, 0<q) {A B : ℕ} (bpos : 0<B)
    (eq : (B:ℚ)*mass P=A) : P.min' hne ≤ B*2^P.card := by
  let p := P.min' hne
  have hp := P.min'_mem hne
  have ppos : 0<(p:ℚ) := by exact_mod_cast pos p hp
  have pone : 1≤(p:ℚ) := by exact_mod_cast pos p hp
  have gt : 1 < mass P := by
    have sub : ({p}:Finset ℕ) ⊆ P := singleton_subset_iff.mpr hp
    have cmp := Finset.prod_le_prod_of_subset_of_one_le (f:=fun r : ℕ => 1+1/(r:ℚ)) sub
      (fun _ _ => by positivity) (fun r _ _ => le_add_of_nonneg_right (by positivity))
    simp only [Finset.prod_singleton] at cmp
    exact lt_of_lt_of_le (by have := one_div_pos.mpr ppos; linarith) cmp
  have ab : B<A := by
    have : (B:ℚ)<A := by nlinarith [show (0:ℚ)<B by exact_mod_cast bpos]
    exact_mod_cast this
  have abQ : (B:ℚ)+1 ≤ A := by exact_mod_cast (show B+1≤A by omega)
  have bound : mass P ≤ (1+1/(p:ℚ))^P.card := by
    unfold mass
    rw [←Finset.prod_const]
    apply Finset.prod_le_prod
    · intro q hq
      positivity
    · intro q hq
      have le : (p:ℚ) ≤ q := by exact_mod_cast P.min'_le q hq
      linarith [one_div_le_one_div_of_le ppos le]
  have hi : 1/(p:ℚ)≤1 := (div_le_iff₀ ppos).mpr (by linarith)
  have bd := bound.trans (chord _ (by positivity) hi _)
  have pb := mul_le_mul_of_nonneg_left bd (show (0:ℚ)≤B by positivity)
  rw [eq] at pb
  have gap := abQ.trans pb
  field_simp at gap
  change p ≤ _
  exact_mod_cast (show (p:ℚ)≤B*(2:ℚ)^P.card by nlinarith)

def cap : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, B => let m := B*2^(k+1); max m (cap k (B*(m+1)))

/-- With at most k factors and integer denominator at most D, every
denominator in an exact unitary abundancy product is bounded explicitly. -/
theorem bounded (k D : ℕ) {A B : ℕ} {P : Finset ℕ} (sz : P.card≤k)
    (pos : ∀ q∈P, 0<q) (hb : 0<B) (hd : B≤D)
    (eq : (B:ℚ)*(∏ q∈P,(1+1/(q:ℚ)))=A) : ∀ q∈P, q≤cap k D := by
  induction k generalizing A B D P with
  | zero =>
    have h : P=∅ := Finset.card_eq_zero.mp (by omega)
    simp [h]
  | succ k ih =>
    intro q hq
    let non : P.Nonempty := ⟨q,hq⟩
    let p := P.min' non
    have hp : p∈P := P.min'_mem non
    let m := D*2^(k+1)
    have pm : p≤m := (smallest non pos hb eq).trans
      (Nat.mul_le_mul hd (Nat.pow_le_pow_right (by decide) sz))
    by_cases same : q=p
    · exact same ▸ (pm.trans (le_max_left ..))
    have erase : P=insert p (P.erase p) := (insert_erase hp).symm
    have eq' := eq
    conv at eq' => lhs; arg 2; rw [erase,prod_insert (notMem_erase _ _)]
    have pp : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
    have reduced : ((B*(p+1):ℕ):ℚ)*(∏ r∈P.erase p,(1+1/(r:ℚ)))=(A*p:ℕ) := by
      push_cast
      field_simp [pp] at eq'
      linear_combination eq'
    have s' : (P.erase p).card≤k := by rw [card_erase_of_mem hp]; omega
    have below := ih (D*(m+1)) s' (fun r hr => pos r (mem_erase.mp hr).2)
      (Nat.mul_pos hb (by omega)) (Nat.mul_le_mul hd (by omega : p+1≤m+1)) reduced
      q (mem_erase.mpr ⟨same,hq⟩)
    exact below.trans (le_max_right ..)
#print axioms bounded
end FixedAbundancyHeight
