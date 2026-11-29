import GlobalOddExponentSuppliers
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Quotient congruence and individual prime witness from @adammcarter's
public Erdős 1052 reductions R1.H2.R1.H1.R1 and R1.H2.R1.H1.R1.H3.R1.H3.R1.
This corollary controls every divisor simultaneously, including the binary base.
-/
namespace FixedBaseDivisorResidue
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod exists_prime_mod3)

/-- If the base already consumes the only factor three, and no other candidate
supplier has even exponent, every divisor of its odd exponent is 1 modulo 3. -/
theorem all_divisors_one {n z d : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (zmod : z % 3 = 2) (he : Odd (n.factorization z))
    (three : n.factorization 3 = 1)
    (suppliers : ∀ p ∈ n.primeFactors, p ≠ 2 → p % 3 = 2 → Odd (n.factorization p))
    (hd : d ∣ n.factorization z) : d % 3 = 1 := by
  obtain ⟨k, hk⟩ := hd
  have parity := hk ▸ he
  have odd := (Nat.odd_mul.mp parity).1
  have oddk := (Nat.odd_mul.mp parity).2
  have dp : d ≠ 0 := by intro h; subst d; exact (by decide : ¬Odd 0) odd
  have zprime := Nat.prime_of_mem_primeFactors hz
  obtain ⟨Q, eqQ, modQ⟩ := exists_quot_mod (z := z) odd
  have threeZ : 3 ∣ z+1 := by omega
  have rem : Q % 3 = d % 3 := (show Q ≡ d [MOD z+1] from modQ).of_dvd threeZ
  have lift : 1 + z^d ∣ 1 + z^n.factorization z := by
    simpa only [hk,pow_mul,one_pow,Nat.add_comm 1] using oddk.nat_add_dvd_pow_add_pow (z^d) 1
  have component : 1 + z^n.factorization z ∣ 2*n := by
    rw [←prod_eq_two_mul hu]
    exact Finset.dvd_prod_of_mem _ hz
  have baseThree : 3 ∣ 1 + z^n.factorization z := by
    apply Dvd.dvd.trans _ lift
    rw [eqQ]
    exact threeZ.mul_right Q
  by_contra missing
  rcases (show d%3=0 ∨ d%3=2 by omega) with zero | two
  · have hQ : 3 ∣ Q := Nat.dvd_of_mod_eq_zero (rem.trans zero)
    have square : 3^2 ∣ 2*n := by
      apply Dvd.dvd.trans _ (lift.trans component)
      rw [eqQ,pow_two]
      exact mul_dvd_mul threeZ hQ
    have small := (Nat.prime_three.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hu.2.ne')).mp square
    rw [Nat.factorization_mul (by decide) hu.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 2), three] at small
    omega
  · obtain ⟨p, pr, pQ, pm⟩ := exists_prime_mod3 Q (rem.trans two)
    have pd : p ∣ 1 + z^d := eqQ ▸ pQ.mul_left (z+1)
    have pz : p ≠ z := by
      intro eq
      subst p
      have one := (Nat.dvd_add_left (dvd_pow_self z dp)).mp pd
      exact zprime.ne_one (Nat.dvd_one.mp one)
    have p2 : p ≠ 2 := by
      rintro rfl
      rcases zprime.eq_two_or_odd with eq | zo
      · subst z
        exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_left (dvd_pow_self 2 dp)).mp pd)
      · have eq2 : Q % 2 = d % 2 := (show Q ≡ d [MOD z+1] from modQ).of_dvd (by omega)
        have := Nat.odd_iff.mp odd
        have := Nat.mod_eq_zero_of_dvd pQ
        omega
    have total := pd.trans (lift.trans component)
    have pn := Nat.mem_primeFactors.mpr ⟨pr, (pr.dvd_mul.mp total).resolve_left
      (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)), hu.2.ne'⟩
    have po := suppliers p pn p2 pm
    have pThree : 3 ∣ 1+p^n.factorization p := by
      have step : p+1 ∣ 1+p^n.factorization p := by
        simpa only [one_pow,Nat.add_comm 1] using po.nat_add_dvd_pow_add_pow p 1
      exact (show 3 ∣ p+1 by omega).trans step
    have scarce := GlobalOddExponentSuppliers.supplier_count hu Nat.prime_three (by decide)
      (P := {p,z}) (by simpa [Finset.insert_subset_iff] using And.intro pn hz)
      (by intro q h; simp only [mem_insert,mem_singleton] at h; rcases h with rfl|rfl <;> assumption)
    simp [pz,three] at scarce

#print axioms all_divisors_one
end FixedBaseDivisorResidue
