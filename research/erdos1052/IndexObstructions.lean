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

theorem exclude_index {n z e k w : ℕ}
    (ban : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ z → p%3=2 → ¬p∣n)
    (seed : z^e+1∣2*n) (factor : w∣z^k+1) (res : w%3=2)
    (oddw : ¬2∣w) (five : ¬5∣w) (exceptional : ¬z∣w) (dk : k∣e) : 2*k∣e := by
  by_contra no
  obtain ⟨u,hu⟩ := dk
  have ou : Odd u := by
    apply Nat.odd_iff.mpr
    by_contra h
    have ue : 2∣u := by omega
    exact no (hu ▸ (by simpa only [Nat.mul_comm 2 k] using Nat.mul_dvd_mul_left k ue))
  obtain ⟨p,pp,pw,rp⟩ := residue_factor w res
  have lifted : z^k+1 ∣ z^e+1 := by
    rw [hu,pow_mul]
    simpa using ou.nat_add_dvd_pow_add_pow (z^k) 1
  have p2 : p≠2 := fun h => oddw (h ▸ pw)
  have cn : Nat.Coprime p 2 := pp.coprime_iff_not_dvd.mpr (fun d => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d))
  exact ban p pp p2 (fun h => five (h ▸ pw)) (fun h => exceptional (h ▸ pw)) rp
    (cn.dvd_of_dvd_mul_left (pw.trans (factor.trans (lifted.trans seed))))

theorem exclude_17_256 {n e : ℕ}
    (ban : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 17 → p%3=2 → ¬p∣n)
    (seed : 17^e+1∣2*n) (dk : 256∣e) : 512∣e :=
  exclude_index (w:=416420137483480695801857) ban seed (by decide) (by decide) (by decide)
    (by decide) (by decide) dk
#print axioms exclude_17_256

theorem exclude_17_2048 {n e : ℕ}
    (ban : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 17 → p%3=2 → ¬p∣n)
    (seed : 17^e+1∣2*n) (dk : 2048∣e) : 4096∣e :=
  exclude_index (w:=52556480513) ban seed (by decide) (by decide) (by decide)
    (by decide) (by decide) dk
#print axioms exclude_17_2048

theorem exclude_17_4096 {n e : ℕ}
    (ban : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 17 → p%3=2 → ¬p∣n)
    (seed : 17^e+1∣2*n) (dk : 4096∣e) : 8192∣e :=
  exclude_index (w:=4169729) ban seed (by decide) (by decide) (by decide)
    (by decide) (by decide) dk
#print axioms exclude_17_4096

theorem exclude_17_8192 {n e : ℕ}
    (ban : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 17 → p%3=2 → ¬p∣n)
    (seed : 17^e+1∣2*n) (dk : 8192∣e) : 16384∣e :=
  exclude_index (w:=65537) ban seed (by decide) (by decide) (by decide)
    (by decide) (by decide) dk
#print axioms exclude_17_8192

theorem exclude_257_256 {n e : ℕ}
    (ban : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 257 → p%3=2 → ¬p∣n)
    (seed : 257^e+1∣2*n) (dk : 256∣e) : 512∣e :=
  exclude_index (w:=25601) ban seed (by decide) (by decide) (by decide)
    (by decide) (by decide) dk
#print axioms exclude_257_256

theorem exclude_257_512 {n e : ℕ}
    (ban : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 257 → p%3=2 → ¬p∣n)
    (seed : 257^e+1∣2*n) (dk : 512∣e) : 1024∣e :=
  exclude_index (w:=40961) ban seed (by decide) (by decide) (by decide)
    (by decide) (by decide) dk
#print axioms exclude_257_512

theorem exclude_257_2048 {n e : ℕ}
    (ban : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 257 → p%3=2 → ¬p∣n)
    (seed : 257^e+1∣2*n) (dk : 2048∣e) : 4096∣e :=
  exclude_index (w:=114689) ban seed (by decide) (by decide) (by decide)
    (by decide) (by decide) dk
#print axioms exclude_257_2048

theorem exclude_257_8192 {n e : ℕ}
    (ban : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 257 → p%3=2 → ¬p∣n)
    (seed : 257^e+1∣2*n) (dk : 8192∣e) : 16384∣e :=
  exclude_index (w:=124665857) ban seed (by decide) (by decide) (by decide)
    (by decide) (by decide) dk
#print axioms exclude_257_8192

