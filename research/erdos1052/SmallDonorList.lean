import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime

theorem small_donor_list {z n p : ℕ} (hz : z=17 ∨ z=257)
    (pr : p.Prime) (dv : p∣n) (lt : p<151) (donor : 5∣p+1 ∨ 7∣p+1)
    (shift : p+1∣2*n) (seven : ¬49∣n)
    (bad : ∀ r : ℕ, r.Prime → r≠2 → r≠5 → r≠z → r%3=2 → ¬r∣n) :
    p=13 ∨ p=19 ∨ p=79 ∨ p=139 := by
  have candidates : ∀ q : Fin 151, q.val.Prime → (5∣q.val+1 ∨ 7∣q.val+1) →
      q.val%3=2 ∨ q.val=13 ∨ q.val=19 ∨ q.val=79 ∨ q.val=97 ∨ q.val=109 ∨ q.val=139 := by
    decide +kernel
  rcases candidates ⟨p,lt⟩ pr donor with rem|h13|h19|h79|rfl|rfl|h139
  · exact False.elim (bad p pr (by omega) (by omega) (by rcases hz with rfl|rfl <;> omega) rem dv)
  · exact Or.inl h13
  · exact Or.inr (Or.inl h19)
  · exact Or.inr (Or.inr (Or.inl h79))
  · exact False.elim (seven ((show Nat.Coprime 49 2 by decide).dvd_of_dvd_mul_left
      ((show 49∣(97+1:ℕ) by decide).trans shift)))
  · have hit : 11∣n := (show Nat.Coprime 11 2 by decide).dvd_of_dvd_mul_left
      ((show 11∣(109+1:ℕ) by decide).trans shift)
    exact False.elim (bad 11 (by decide) (by decide) (by decide) (by omega) (by decide) hit)
  · exact Or.inr (Or.inr (Or.inr h139))

#print axioms small_donor_list
