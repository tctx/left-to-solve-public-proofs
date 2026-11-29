import MixedCyclotomicValue
import MixedCyclotomicPowerDensity

/-! Move the exponent count back to the actual family of cyclotomic indices
n*q^i. The prime q is already present in the index n. -/
namespace MixedCyclotomicEleven
open Polynomial MixedCyclotomicPhase MixedCyclotomicTower

theorem power_index {n q : ℕ} (hq : q.Prime) (hd : q∣n) (i x : ℕ) :
    value (n*q^i) x=value n (x^(q^i)) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    have eq := congrArg (fun f : ℤ[X] => (f.eval (x:ℤ)).natAbs)
      (cyclotomic_expand_eq_cyclotomic hq (dvd_mul_of_dvd_left hd (q^i)) ℤ)
    have step : value ((n*q^i)*q) x=value (n*q^i) (x^q) := by
      simpa only [value,expand_eval,Nat.cast_pow] using eq.symm
    rw [pow_succ,←Nat.mul_assoc,step,ih,←pow_mul,Nat.mul_comm q]

theorem index_density {qs n a q} (fresh : Fresh qs n) (mixed : Mixed qs)
    (unit : i5 a≠0) (prime : q.Prime) (present : q∣n) (allowedQ : allowed (i5 q)) (j L : ℕ) :
    let N := ((List.range' j L).filter (fun i=>i11 (value (n*q^i) (257^a)) != 1)).length
    3*L/4≤N ∧ N≤(3*L+3)/4 := by
  have same (i : ℕ) : value (n*q^i) (257^a)=value n (257^(a*q^i)) := by
    rw [power_index prime present,←pow_mul]
  simpa only [same,countPowers] using density mixed (source_chain fresh) unit allowedQ j L

#print axioms index_density
end MixedCyclotomicEleven
