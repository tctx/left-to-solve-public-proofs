import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Prime.Basic

namespace Fixed257
/-- A bound on the prime divisors and divisor count bounds the integer itself. -/
theorem prime_alphabet (L m : ℕ) (hL : 0<L) (hm : 0<m)
    (letters : ∀p, p.Prime → p∣m → p≤L) :
    m≤L^(m.divisors.card-1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases one : m=1
    · subst m; simp
    obtain ⟨p,prime,div⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨u,hu⟩ := div
    have up : 0<u := by
      by_contra! hh
      simp [Nat.eq_zero_of_le_zero hh] at hu
      omega
    have smaller : u<m := by
      rw [hu]
      simpa using Nat.mul_lt_mul_of_pos_right prime.one_lt up
    have ud : u∣m := ⟨p,hu.trans (Nat.mul_comm ..)⟩
    have subset := Nat.divisors_subset_of_dvd hm.ne' ud
    have lt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset subset).mpr
      ⟨m,Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩,fun bad => smaller.not_ge (Nat.divisor_le bad)⟩)
    have nz := Finset.card_pos.mpr (show u.divisors.Nonempty from
      ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,up.ne'⟩⟩)
    have prior := ih u smaller up (fun q qp dq => letters q qp (dq.trans ud))
    have lp := letters p prime ⟨u,hu⟩
    calc m = p*u := hu
         _ ≤ L*L^(u.divisors.card-1) := Nat.mul_le_mul lp prior
         _ = L^(u.divisors.card-1+1) := (pow_succ' ..).symm
         _ ≤ L^(m.divisors.card-1) := Nat.pow_le_pow_right hL (by omega)

#print axioms prime_alphabet
end Fixed257
