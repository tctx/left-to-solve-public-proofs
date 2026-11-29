import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum.Prime

set_option exponentiation.threshold 10000
set_option maxRecDepth 20000

private theorem residue_factor (w : ℕ) : w%3=2 → ∃ p : ℕ, p.Prime ∧ p∣w ∧ p%3=2 := by
  induction w using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a prime ih =>
    intro rem
    by_cases hp : p%3=2
    · exact ⟨p,prime,dvd_mul_right _ _,hp⟩
    have ha : a%3=2 := by
      by_contra hn
      have small := Nat.mul_le_mul (show p%3≤1 by omega) (show a%3≤1 by omega)
      rw [Nat.mul_mod] at rem
      omega
    obtain ⟨q,hq,dq,rq⟩ := ih ha
    exact ⟨q,hq,dvd_mul_of_dvd_right dq _,rq⟩


namespace Fixed257Width
open Finset
/-- Among all unmarked ordinary primes 3 modulo 8 at most one occurs
in each residue class modulo 3. -/
theorem distinct_residues {P : Finset ℕ} (pr : ∀ p∈P,p.Prime)
    (closed : ∀ r,r.Prime → r≠2 → r≠257 → ∀ p∈P,r∣p+1 → r∈P)
    (owned : ∀ r∈P, ∀ p∈P, ∀ q∈P, r∣p+1 → r∣q+1 → p=q) :
    (P.filter (fun p => p%8=3 ∧ ¬257∣p+1)).card ≤ 3 := by
  let U := P.filter (fun p => p%8=3 ∧ ¬257∣p+1)
  have single (p : ℕ) (hp : p∈P) (q : ℕ) (hq : q∈P)
      (rp : p%3=2) (rq : q%3=2) : p=q := by
    have d : 3∣p+1 := by omega
    exact owned 3 (closed 3 (by decide) (by decide) (by decide) p hp d)
      p hp q hq d (by omega)
  have witness (p : ℕ) (hp : p∈U) (rp : p%3=1) : ∃ r∈P, r%3=2 ∧ r∣p+1 := by
    obtain ⟨mem,r8,no⟩ := mem_filter.mp hp
    let w := (p+1)/4
    have eq : p+1=4*w := by dsimp [w]; omega
    obtain ⟨r,prime,dv,r3⟩ := residue_factor w (by dsimp [w]; omega)
    have d : r∣p+1 := eq ▸ dvd_mul_of_dvd_right dv 4
    have odd : r≠2 := by rintro rfl; dsimp [w] at dv; omega
    have nr : r≠257 := fun h => no (h ▸ d)
    exact ⟨r,closed r prime odd nr p mem d,r3,d⟩
  change U.card ≤ 3
  calc
    U.card ≤ (range 3).card := by
      apply card_le_card_of_injOn (fun p : ℕ => p%3)
      · intro p _
        exact mem_range.mpr (Nat.mod_lt _ (by decide))
      · intro p hp q hq eq
        have pP := (mem_filter.mp hp).1
        have qP := (mem_filter.mp hq).1
        change p%3=q%3 at eq
        by_cases zero : p%3=0
        · have a := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (pr p pP)).mp
              (show 3∣p by omega)
          have b := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (pr q qP)).mp
              (show 3∣q by omega)
          omega
        by_cases one : p%3=1
        · obtain ⟨r,hr,rr,dr⟩ := witness p hp one
          obtain ⟨t,ht,rt,dt⟩ := witness q hq (by omega)
          have id := single r hr t ht rr rt
          subst t
          exact owned r hr p pP q qP dr dt
        exact single p pP q qP (by omega) (by omega)
    _ = 3 := card_range _
#print axioms distinct_residues
end Fixed257Width
