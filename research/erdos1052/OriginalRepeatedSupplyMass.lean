import OriginalRepeatedShiftGcd
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-! Disjoint large shift gcds multiply inside the actual squarefree ordinary part. -/
namespace OriginalRepeatedSupplyMass
open Finset OriginalRepeatedShiftGcd

theorem product_bound {s : Finset ℕ} {f : ℕ→ℕ} {N B : ℕ} (pos : 0<N)
    (pair : (s : Set ℕ).Pairwise (fun i j=>(f i).Coprime (f j)))
    (each : ∀i∈s,B ≤ f i ∧ f i∣N) : B^s.card ≤ N := by
  have dvd : (∏i∈s,f i)∣N := by
    rw [←s.lcm_eq_prod pair]
    exact Finset.lcm_dvd (fun i hi=>(each i hi).2)
  have low := Finset.prod_le_prod' (fun i hi=>(each i hi).1)
  exact (by simpa using low : B^s.card ≤ ∏i∈s,f i).trans (Nat.le_of_dvd pos dvd)

theorem ordinary_mass {n k u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=2^k*u) (hu : Odd u) :
    (2^k+1)^u.divisors.card ≤ squarefreePart n := by
  obtain ⟨f,_,visits,disjoint⟩ := OriginalRepeatedShiftGcd.census hn rep exp hu
  have pos : 0<squarefreePart n := Finset.prod_pos (fun p hp=>
    (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hp).1)).pos)
  apply product_bound pos disjoint
  intro i hi
  exact ⟨(visits i hi).2.2.2, Nat.gcd_dvd_right _ _⟩
#print axioms ordinary_mass
end OriginalRepeatedSupplyMass
