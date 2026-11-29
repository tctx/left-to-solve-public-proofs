import MixedCyclotomicEleven
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import MixedCyclotomicPhase
import Mathlib.Tactic.Ring

/-! Compute the mod-11 obstruction for the cyclotomic value itself. -/
namespace MixedCyclotomicEleven
open Polynomial

noncomputable def value (n x : ℕ) := ((cyclotomic n ℤ).eval (x:ℤ)).natAbs

private theorem expand_value {n p : ℕ} (hp : p.Prime) (fresh : ¬p∣n) (x : ℕ) :
    value (n*p) x * value n x = value n (x^p) := by
  have e := congrArg (fun f : ℤ[X] => (f.eval (x:ℤ)).natAbs)
    (cyclotomic_expand_eq_cyclotomic_mul hp fresh ℤ)
  simpa only [value,expand_eval,eval_mul,Int.natAbs_mul,Nat.cast_pow] using e.symm

private theorem two (x : ℕ) : value 2 x=x+1 := by
  simp only [value,cyclotomic_two,eval_add,eval_X,eval_one]
  exact Int.natAbs_natCast (x+1)

theorem mixed_factor {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (q2 : q≠2) (r2 : r≠2)
    (different : r≠q) (x : ℕ) :
    value (2*q*r) x*((x^q+1)*(x^r+1))=(x^(q*r)+1)*(x+1) := by
  have fresh : ¬q∣2 := fun h=>q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have freshR : ¬r∣2*q := by
    intro h
    rcases hr.dvd_mul.mp h with a|b
    · exact r2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp a)
    · exact different ((Nat.prime_dvd_prime_iff_eq hr hq).mp b)
  have a := expand_value hq fresh x
  have b := expand_value hq fresh (x^r)
  simp only [two] at a b
  have c := expand_value hr freshR x
  calc
    _ = (value (2*q*r) x * value (2*q) x)*(x^r+1)*(x+1) := by rw [←a]; ring
    _ = ((x^r)^q+1)*(x+1) := by rw [c,b]
    _ = _ := by rw [←pow_mul,Nat.mul_comm r q]

theorem value_not_one {a q r : ℕ} (unit : a%5≠0) (inv : q%5=4) (moves : r%5≠1)
    (hq : q.Prime) (hr : r.Prime) (q2 : q≠2) (r2 : r≠2) (different : r≠q) :
    value (2*q*r) (257^a)%11≠1 := by
  apply mixed_residue unit inv moves
  simpa only [←pow_mul,Nat.mul_assoc] using mixed_factor hq hr q2 r2 different (257^a)

inductive EligibleIndex : ℕ → Prop
  | seed {q : ℕ} (prime : q.Prime) (odd : q≠2) (inverse : MixedCyclotomicTower.i5 q=4) : EligibleIndex (2*q)
  | step {n q : ℕ} (old : EligibleIndex n) (prime : q.Prime) (fresh : ¬q∣n)
      (moves : MixedCyclotomicTower.i5 q≠1) : EligibleIndex (n*q)

theorem index_tower {n : ℕ} (h : EligibleIndex n) :
    MixedCyclotomicTower.Tower (fun a=>value n (257^a)) := by
  induction h with
  | @seed q prime odd inverse =>
    apply MixedCyclotomicTower.Tower.seed inverse
    intro a
    have fresh : ¬q∣2 := fun h=>odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
    simpa only [two,←pow_mul] using expand_value prime fresh (257^a)
  | @step n q old prime fresh moves ih =>
    apply MixedCyclotomicTower.Tower.step ih moves
    intro a
    simpa only [←pow_mul] using expand_value prime fresh (257^a)

theorem tower_value_not_one {n a : ℕ} (idx : EligibleIndex n) (unit : a%5≠0) :
    value n (257^a)%11≠1 := MixedCyclotomicTower.not_one (F:=fun t=>value n (257^t)) (a:=a) (index_tower idx) unit

/-- Adjoin distinct prime factors to the initial cyclotomic index 2. -/
inductive Fresh : List ℕ → ℕ → Prop
  | base : Fresh [] 2
  | step {qs n q} (old : Fresh qs n) (prime : q.Prime) (fresh : ¬q∣n) : Fresh (q::qs) (n*q)

theorem source_chain {qs n} (h : Fresh qs n) :
    MixedCyclotomicSignature.Chain qs (fun a=>value n (257^a)) := by
  induction h with
  | base =>
    simp only [two]
    exact MixedCyclotomicSignature.Chain.base
  | @step qs n q old prime fresh ih =>
    apply MixedCyclotomicSignature.Chain.step ih
    intro a
    simpa only [←pow_mul] using expand_value prime fresh (257^a)

theorem value_exception {qs n a} (h : Fresh qs n) (mixed : MixedCyclotomicPhase.Mixed qs)
    (unit : MixedCyclotomicTower.i5 a≠0) :
    (MixedCyclotomicTower.i11 (value n (257^a))=1 ↔ MixedCyclotomicTower.i5 a=MixedCyclotomicPhase.phase qs) ∧
      MixedCyclotomicPhase.phase qs≠0 := MixedCyclotomicPhase.exact_exception mixed (source_chain h) unit

#print axioms value_exception
#print axioms tower_value_not_one
#print axioms value_not_one
end MixedCyclotomicEleven
