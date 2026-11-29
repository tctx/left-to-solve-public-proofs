import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1
import Mathlib.Algebra.Ring.GeomSum

/-!
# Odd-exponent suppliers in a unitary-perfect integer

The unitary product identity of Subbarao and Warren (1966) is used
through @adammcarter's public Erdős 1052 reduction R1.H2.R1. The count applies to arbitrary unitary-perfect integers
and permits several repeated odd primes.
-/

namespace GlobalOddExponentSuppliers

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

private theorem component_mem {n z p : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ z ^ n.factorization z + 1) : p ∈ n.primeFactors := by
  have component : 1 + z ^ n.factorization z ∣ 2 * n := by
    rw [← prod_eq_two_mul hu]
    exact Finset.dvd_prod_of_mem _ hz
  have total := hd.trans (by simpa [Nat.add_comm] using component : z ^ n.factorization z + 1 ∣ 2 * n)
  exact Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_mul.mp total).resolve_left
    (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)), hu.2.ne'⟩

/-- Every distinct component that contributes a prime t costs at least
one unit of the t-adic valuation of n, for t different from two. -/
theorem supplier_count {n t : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (ht : t.Prime) (ht2 : t ≠ 2) {P : Finset ℕ} (sub : P ⊆ n.primeFactors)
    (supplies : ∀ p ∈ P, t ∣ 1 + p ^ n.factorization p) :
    P.card ≤ n.factorization t := by
  let f := fun p : ℕ => (1 + p ^ n.factorization p).factorization t
  have lower : P.card ≤ ∑ p ∈ P, f p := by
    calc
      P.card = ∑ _p ∈ P, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun p hp =>
        ht.factorization_pos_of_dvd (by omega) (supplies p hp)
  have total := congrArg (fun u : ℕ => u.factorization t) (prod_eq_two_mul hu)
  rw [Nat.factorization_prod_apply (fun p _ => by omega),
    Nat.factorization_mul (by decide) hu.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun h => ht2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp h)),
    zero_add] at total
  exact (lower.trans (Finset.sum_le_sum_of_subset_of_nonneg sub (by simp))).trans_eq total

/-- An odd prime divisor of z+1 with t dividing p+1 either feeds t or
has even exponent (hence is a repeated odd prime). -/
theorem component_shift_count {n z t : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors)
    (ht : t.Prime) (ht2 : t ≠ 2) {P : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime) (oddPrime : ∀ p ∈ P, p ≠ 2)
    (shift : ∀ p ∈ P, p ∣ z ^ n.factorization z + 1) (residue : ∀ p ∈ P, t ∣ p + 1) :
    P.card ≤ n.factorization t +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ Even (n.factorization p))).card := by
  have sub : P ⊆ n.primeFactors := fun p hp =>
    component_mem hu hz (pr p hp) (oddPrime p hp) (shift p hp)
  let pred := fun p : ℕ => Odd (n.factorization p)
  have good := supplier_count hu ht ht2 (P := P.filter pred)
    (fun p hp => sub (mem_filter.mp hp).1) (by
      intro p hp
      obtain ⟨hp, odd⟩ := mem_filter.mp hp
      have h := (show Odd (n.factorization p) from odd).nat_add_dvd_pow_add_pow (x := p) (y := 1)
      exact (residue p hp).trans (by simpa [Nat.add_comm] using h))
  have bad : (P.filter (fun p => ¬pred p)).card ≤
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ Even (n.factorization p))).card := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp, no⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨sub hp, oddPrime p hp,
      (Nat.even_or_odd (n.factorization p)).resolve_right no⟩
  have split := P.card_filter_add_card_filter_not pred
  omega

/-- All odd multiples of d in the exponent share the same obstruction on z^d+1. -/
theorem odd_multiple_shift_count {n z t d k : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (he : n.factorization z = d*k) (hk : Odd k)
    (ht : t.Prime) (ht2 : t ≠ 2) {P : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime) (oddPrime : ∀ p ∈ P, p ≠ 2)
    (shift : ∀ p ∈ P, p ∣ z^d + 1) (residue : ∀ p ∈ P, t ∣ p + 1) :
    P.card ≤ n.factorization t +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ Even (n.factorization p))).card := by
  apply component_shift_count hu hz ht ht2 pr oddPrime _ residue
  intro p hp
  refine (shift p hp).trans ?_
  simpa [he, pow_mul] using hk.nat_add_dvd_pow_add_pow (x := z^d) (y := 1)

theorem odd_shift_count {n z t : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (he : Odd (n.factorization z))
    (ht : t.Prime) (ht2 : t ≠ 2) {P : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime) (oddPrime : ∀ p ∈ P, p ≠ 2)
    (shift : ∀ p ∈ P, p ∣ z + 1) (residue : ∀ p ∈ P, t ∣ p + 1) :
    P.card ≤ n.factorization t +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ Even (n.factorization p))).card := by
  exact odd_multiple_shift_count (d := 1) (k := n.factorization z) hu hz (by simp) he ht ht2
    pr oddPrime (by simpa using shift) residue

/-- Budget form specialized to the residue class 2 modulo 3. -/
theorem three_budget {n z B r : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (he : Odd (n.factorization z))
    (valuation : n.factorization 3 ≤ B)
    (repeats : (n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)).card ≤ r)
    {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) (oddPrime : ∀ p ∈ P, p ≠ 2)
    (shift : ∀ p ∈ P, p ∣ z + 1) (residue : ∀ p ∈ P, p % 3 = 2) :
    P.card ≤ B + r := by
  have base := odd_shift_count hu hz he Nat.prime_three (by decide) pr oddPrime shift
    (fun p hp => by have h := residue p hp; omega)
  have sub : n.primeFactors.filter (fun p => p ≠ 2 ∧ Even (n.factorization p)) ⊆
      n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p) := by
    intro p hp
    obtain ⟨hp, oddp, k, hk⟩ := mem_filter.mp hp
    have pos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
      hu.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    exact mem_filter.mpr ⟨hp, oddp, by omega⟩
  exact base.trans (Nat.add_le_add valuation ((Finset.card_le_card sub).trans repeats))

/-- If z is the only possible repeated odd prime and z differs from
three, at most one eligible odd prime can divide z+1. -/
theorem unique_repeat_three {n z : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (he : Odd (n.factorization z)) (hz3 : z ≠ 3)
    (unique : ∀ p ∈ n.primeFactors, p ≠ 2 → 2 ≤ n.factorization p → p = z)
    {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) (oddPrime : ∀ p ∈ P, p ≠ 2)
    (shift : ∀ p ∈ P, p ∣ z + 1) (residue : ∀ p ∈ P, p % 3 = 2) :
    P.card ≤ 1 := by
  have three : n.factorization 3 ≤ 1 := by
    by_contra! high
    have hm : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
      Nat.dvd_of_factorization_pos (by omega), hu.2.ne'⟩
    exact hz3 (unique 3 hm (by decide) high).symm
  have none : n.primeFactors.filter (fun p => p ≠ 2 ∧ Even (n.factorization p)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hm, hp2, k, hk⟩ := mem_filter.mp hp
    have pos := (Nat.prime_of_mem_primeFactors hm).factorization_pos_of_dvd
      hu.2.ne' (Nat.dvd_of_mem_primeFactors hm)
    have eq := unique p hm hp2 (by omega)
    subst p
    obtain ⟨j, hj⟩ := he
    omega
  have base := odd_shift_count hu hz he Nat.prime_three (by decide) pr oddPrime shift
    (fun p hp => by have h := residue p hp; omega)
  simpa [none] using base.trans (Nat.add_le_add_right three _)

/-- A repeated odd z of odd exponent cannot consume any of the
even-exponent exceptions in the supplier estimate. -/
theorem even_exceptions_lt_repeats {n z : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hz2 : z ≠ 2) (rep : 2 ≤ n.factorization z)
    (he : Odd (n.factorization z)) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ Even (n.factorization p))).card <
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)).card := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ?_
  · intro p hp
    obtain ⟨hm, hp2, k, hk⟩ := mem_filter.mp hp
    have pos := (Nat.prime_of_mem_primeFactors hm).factorization_pos_of_dvd
      hu.2.ne' (Nat.dvd_of_mem_primeFactors hm)
    exact mem_filter.mpr ⟨hm, hp2, by omega⟩
  · refine ⟨z, mem_filter.mpr ⟨hz, hz2, rep⟩, ?_⟩
    intro h
    obtain ⟨_, _, k, hk⟩ := mem_filter.mp h
    obtain ⟨j, hj⟩ := he
    omega

/-- Among more test primes than repeated odd factors, at least one
has valuation at most one. In particular the target can depend on n. -/
theorem exists_small_target {n r : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (repeats : (n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)).card ≤ r)
    {T : Finset ℕ} (large : r < T.card) (pr : ∀ t ∈ T, t.Prime)
    (oddPrime : ∀ t ∈ T, t ≠ 2) : ∃ t ∈ T, n.factorization t ≤ 1 := by
  by_contra! high
  have sub : T ⊆ n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p) := by
    intro t ht
    have h := high t ht
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr t ht, Nat.dvd_of_factorization_pos
      (by omega), hu.2.ne'⟩, oddPrime t ht, h⟩
  exact (Nat.not_le_of_gt large) ((Finset.card_le_card sub).trans repeats)

#print axioms even_exceptions_lt_repeats
#print axioms exists_small_target
#print axioms unique_repeat_three
#print axioms supplier_count
#print axioms component_shift_count
#print axioms odd_multiple_shift_count
#print axioms odd_shift_count
#print axioms three_budget
end GlobalOddExponentSuppliers
