import BinaryFibreFactorization
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Radical.NatInt

namespace BinaryFibreFactorization
open Finset Polynomial UniqueFactorizationMonoid

/-- Substitution by `X^k` raises the index by `k` when `k` has no new prime factors. -/
theorem expand_cyclotomic_of_prime_support (R : Type*) [CommRing R] (n k : ℕ)
    (hk : 0<k) (support : ∀ p : ℕ, p.Prime → p∣k → p∣n) :
    expand R k (cyclotomic n R) = cyclotomic (n*k) R := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases one : k=1
    · simp [one]
    obtain ⟨p,hp,pk⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨v,hv⟩ := pk
    have vp : 0<v := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hv
      omega
    have small : v<k := by rw [hv]; simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt vp
    have vk : v∣k := by rw [hv]; exact dvd_mul_left v p
    have pn : p∣n := support p hp ⟨v,hv⟩
    calc
      expand R k (cyclotomic n R) = expand R p (expand R v (cyclotomic n R)) := by
        rw [hv,expand_mul]
      _ = expand R p (cyclotomic (n*v) R) := by
        rw [ih v small vp (fun q hq qv => support q hq (qv.trans vk))]
      _ = cyclotomic ((n*v)*p) R := cyclotomic_expand_eq_cyclotomic hp
        (dvd_mul_of_dvd_left pn v) R
      _ = cyclotomic (n*k) R := by rw [hv]; congr 1; ring

/-- The full polynomial substitution for the binary divisor fibre, over every commutative ring. -/
theorem cyclotomic_double_radical (R : Type*) [CommRing R] {d : ℕ} (hd : 0<d) :
    cyclotomic (2*d) R = expand R (d/radical d) (cyclotomic (2*radical d) R) := by
  let r := radical d
  let k := d/r
  have rd : r∣d := radical_dvd_self
  have factor : r*k=d := by change r*(d/r)=d; rw [Nat.mul_comm, Nat.div_mul_cancel rd]
  have kp : 0<k := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at factor
    omega
  have kd : k∣d := by rw [←factor]; exact dvd_mul_left k r
  have support (p : ℕ) (hp : p.Prime) (pk : p∣k) : p∣2*r := by
    have pr : p∣r := by
      change p ∣ radical d
      rw [Nat.radical_eq_prod_primeFactors]
      exact Finset.dvd_prod_of_mem (fun q : ℕ => q) (Nat.mem_primeFactors.mpr ⟨hp,pk.trans kd,hd.ne'⟩)
    exact pr.trans (dvd_mul_left r 2)
  change cyclotomic (2*d) R = expand R k (cyclotomic (2*r) R)
  rw [expand_cyclotomic_of_prime_support R (2*r) k kp support, Nat.mul_assoc, factor]

/-- At every natural base, evaluation at label `d` equals the radical label evaluated
at the powered base. In particular this applies to all odd nonsquarefree labels. -/
theorem fibre_radical (b : ℕ) {d : ℕ} (hd : 0<d) :
    fibre b d = fibre (b^(d/radical d)) (radical d) := by
  unfold fibre
  rw [cyclotomic_double_radical ℤ hd, expand_eval, Nat.cast_pow]

/-- Normalization by the leading power commutes with radical substitution at odd labels. -/
theorem normalized_fibre_radical (b : ℕ) {d : ℕ} (odd : Odd d) :
    (fibre b d : ℚ) / (b:ℚ)^d.totient =
      (fibre (b^(d/radical d)) (radical d) : ℚ) /
        ((b^(d/radical d):ℕ):ℚ)^(radical d).totient := by
  have hd : 0<d := by obtain ⟨k,hk⟩ := odd; omega
  have oddRad : Odd (radical d) := Odd.of_dvd_nat odd radical_dvd_self
  have degree := congrArg Polynomial.natDegree (cyclotomic_double_radical ℤ hd)
  simp only [natDegree_expand,natDegree_cyclotomic,Nat.totient_two_mul_of_odd odd,
    Nat.totient_two_mul_of_odd oddRad] at degree
  have deg : d.totient = d/radical d * (radical d).totient := degree.trans (Nat.mul_comm ..)
  rw [fibre_radical b hd, deg, Nat.cast_pow, pow_mul]

/-- The same evaluation formula using just the finite product of distinct primes. -/
theorem fibre_primeFactors_prod (b : ℕ) {d : ℕ} (hd : 0<d) :
    fibre b d = fibre (b^(d/(∏ p ∈ d.primeFactors, p))) (∏ p ∈ d.primeFactors, p) := by
  simpa only [Nat.radical_eq_prod_primeFactors] using fibre_radical b hd

/-- When `d` is nonsquarefree, its radical quotient is at least the stated lower
bound on prime divisors of `d`. The assignment's threshold is `L = 5`. -/
theorem le_radical_quotient {d L : ℕ} (hd : 0<d) (hs : ¬Squarefree d)
    (low : ∀ p : ℕ, p.Prime → p∣d → L≤p) : L≤d/radical d := by
  let k := d/radical d
  have factor : k*radical d=d := Nat.div_mul_cancel radical_dvd_self
  have kp : 0<k := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at factor
    omega
  have ne : k≠1 := by
    intro one
    rw [one,one_mul] at factor
    exact hs (factor ▸ squarefree_radical)
  obtain ⟨p,hp,pk⟩ := Nat.exists_prime_and_dvd ne
  have kd : k∣d := by rw [←factor]; exact dvd_mul_right k (radical d)
  exact (low p hp (pk.trans kd)).trans (Nat.le_of_dvd kp pk)

#print axioms normalized_fibre_radical
#print axioms fibre_primeFactors_prod
#print axioms le_radical_quotient
#print axioms expand_cyclotomic_of_prime_support
#print axioms cyclotomic_double_radical
#print axioms fibre_radical
end BinaryFibreFactorization
