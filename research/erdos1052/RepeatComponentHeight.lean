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
namespace FixedAbundancyHeight
open Finset

/-- A natural-number balance suffices for the rational product bound. -/
theorem natural_balance {k A D : ℕ} {Q : Finset ℕ}
    (sz : Q.card≤k) (pos : ∀ q∈Q,0<q) (dpos : 0<D)
    (bal : D*(∏q∈Q,(q+1))=A*(∏q∈Q,q)) : ∀ q∈Q,q≤cap k D := by
  have eq : (D:ℚ)*(∏q∈Q,((q:ℚ)+1))=(A:ℚ)*(∏q∈Q,(q:ℚ)) := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Nat.cast_prod] using congrArg (fun z : ℕ => (z:ℚ)) bal
  have nn : (∏q∈Q,(q:ℚ))≠0 := Finset.prod_ne_zero_iff.mpr
    (fun q hq => by exact_mod_cast (pos q hq).ne')
  apply bounded k D sz pos dpos le_rfl
  have terms (q : ℕ) (hq : q∈Q) : 1+1/(q:ℚ)=((q:ℚ)+1)/q := by
    have nz : (q:ℚ)≠0 := by exact_mod_cast (pos q hq).ne'
    field_simp
  rw [Finset.prod_congr rfl terms,Finset.prod_div_distrib,←mul_div_assoc]
  exact (div_eq_iff nn).mpr eq

/-- Fixed dyadic charge h and cross valuation j bound the repeated seed
and each prime in its component. The bound is independent of a and e. -/
theorem component {z e h j : ℕ} {T : Finset ℕ} (posz : 0<z) (je : j≤e)
    (pos : ∀q∈T,0<q) (fresh : z^e∉T) (weight : ℕ→ℕ)
    (paid : ∀q∈T,1≤weight q) (height : 1+(∑q∈T,weight q)=h)
    (eq : (1+z^e)*(∏q∈T,(q+1))=2^h*z^(e-j)*(∏q∈T,q)) :
    z^e≤cap h (z^j) ∧ ∀q∈T,q≤cap h (z^j) := by
  let Q := insert (z^e) T
  have count : T.card≤∑q∈T,weight q := by
    calc
      T.card = ∑ _q∈T,(1:ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum paid
  have sz : Q.card≤h := by
    rw [show Q.card=T.card+1 from card_insert_of_notMem fresh,←height,Nat.add_comm 1]
    exact Nat.add_le_add_right count 1
  have total : z^j*(∏q∈Q,(q+1))=2^h*(∏q∈Q,q) := by
    dsimp only [Q]
    rw [prod_insert fresh,prod_insert fresh,Nat.add_comm (z^e) 1,eq]
    have split : z^j*z^(e-j)=z^e := by rw [←pow_add,Nat.add_sub_of_le je]
    calc
      _ = 2^h*((z^j*z^(e-j))*(∏q∈T,q)) := by ring
      _ = _ := by rw [split]
  have bd := natural_balance sz (fun q hq => (mem_insert.mp hq).elim
    (fun h' => h' ▸ Nat.pow_pos posz) (pos q)) (Nat.pow_pos posz) total
  exact ⟨bd _ (mem_insert_self ..), fun q hq => bd q (mem_insert_of_mem hq)⟩
#print axioms component
end FixedAbundancyHeight
