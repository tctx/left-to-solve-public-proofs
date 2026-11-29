import MixedPhaseUniform
import DivisorFibreLeafCensus

/-! In a valuation class with 2^k congruent to 3 modulo 5, the presence
of both moving prime classes in the multiplier forces a second leaf for
three quarters of the squarefree products of any chosen such primes. -/
namespace MixedPhaseQuarter
open Finset LargestChildForest MixedCyclotomicTower MixedCyclotomicPhase

theorem leaf_bound {a k u q r : ℕ} {P V : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 3≤k) (hu : Odd u)
    (a3 : i5 (2^k)=3) (q2 : i5 q=2) (r3 : i5 r=3) (hq : q∉V) (hr : r∉V)
    (inside : insert q (insert r V)⊆u.primeFactors)
    (moving : ∀p∈insert q (insert r V),allowed (i5 p)) :
    u.divisors.card+1+3*2^V.card≤(P.filter (fun p=>children P p=∅)).card := by
  have hu0 : u≠0 := by obtain ⟨b,hb⟩:=hu; omega
  have odd (p : ℕ) (h : p∈insert q (insert r V)) : p≠2 := by
    have div := (Nat.mem_primeFactors.mp (inside h)).2.1
    intro eq
    subst p
    obtain ⟨b,hb⟩:=hu
    omega
  obtain ⟨D,sub,card,good⟩ := witnesses hu0 V q2 r3 hq hr a3 inside
    (fun p hp=>⟨odd p hp,moving p hp⟩)
  have count := MixedPrimePowerLeafBudget.of_mod_eleven pr bal seed hk hu sub
    (fun h=>(good 1 h).1 rfl) (fun _ hd=>(good _ hd).2)
  simpa only [card] using count

theorem uniform_leaf_bound {a k u q r : ℕ} {P V : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 3≤k) (hu : Odd u)
    (q2 : i5 q=2) (r3 : i5 r=3) (hq : q∉V) (hr : r∉V)
    (inside : insert q (insert r V)⊆u.primeFactors)
    (moving : ∀p∈insert q (insert r V),allowed (i5 p)) :
    u.divisors.card+3*2^V.card≤(P.filter (fun p=>children P p=∅)).card := by
  have hu0 : u≠0 := by obtain ⟨b,hb⟩:=hu; omega
  have odd (p : ℕ) (h : p∈insert q (insert r V)) : p≠2 := by
    have div := (Nat.mem_primeFactors.mp (inside h)).2.1
    intro eq
    subst p
    obtain ⟨b,hb⟩:=hu
    omega
  have unit : i5 (2^k)≠0 := by
    intro h
    have z : (2:ℕ)^k%5=0 := congrArg Fin.val h
    exact (by decide : ¬5∣2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero z))
  obtain ⟨D,sub,card,good⟩ := uniform_witnesses hu0 V q2 r3 hq hr unit inside
    (fun p hp=>⟨odd p hp,moving p hp⟩)
  have count := MixedPrimePowerLeafBudget.of_mod_eleven pr bal seed hk hu sub
    (fun h=>(good 1 h).1 rfl) (fun _ hd=>(good _ hd).2)
  omega

#print axioms uniform_leaf_bound
#print axioms leaf_bound
end MixedPhaseQuarter
