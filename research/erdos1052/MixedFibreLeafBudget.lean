import K19CoreLeafBudget
import DivisorFibreLeafCensus
import MixedCyclotomicValue
import ActualRadicalCyclotomicEnvelope
import ElevenPrimePowerResidues

/-! A simultaneous lower bound counts ordinary leaves once per divisor
label and once again for prime-power labels, squarefree cyclotomic towers,
and their radical lifts whose added exponent is prime to five. -/
namespace MixedPrimePowerLeafBudget
open Finset BinaryFibreFactorization LargestChildForest UniqueFactorizationMonoid

theorem prime_power_eq {k q j : ℕ} (pq : q.Prime) (oq : Odd q) (hj : 0<j) :
    fibre (257^(2^k)) (q^j) = ElevenPrimePowerResidues.fibre k q j := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let b := (257:ℕ)^(2^k)
  have hb : 1<b := Nat.one_lt_pow (by positivity) (by decide)
  have cumulative (t : ℕ) : b^(q^t)+1 = ∏i∈range (t+1),fibre b (q^i) :=
    (product_fibres hb (oq.pow)).trans (Nat.prod_divisors_prime_pow pq)
  have h := cumulative (s+1)
  rw [prod_range_succ,←cumulative s] at h
  change fibre b (q^(s+1))=(b^(q^(s+1))+1)/(b^(q^s)+1)
  rw [h,Nat.mul_div_cancel_left _ (by positivity)]

inductive Eligible (d : ℕ) : Prop
  | prime_power (q j : ℕ) (pq : q.Prime) (oq : Odd q) (hj : 0<j)
      (move : q%5=2 ∨ q%5=3 ∨ q%5=4 ∨ (q=5 ∧ j=1)) (label : d=q^j) : Eligible d
  | tower (nonbase : d≠1) (index : MixedCyclotomicEleven.EligibleIndex (2*d)) : Eligible d
  | radical_tower (nonbase : d≠1) (unit : ¬5∣d/radical d)
      (index : MixedCyclotomicEleven.EligibleIndex (2*radical d)) : Eligible d

noncomputable def extra (u : ℕ) : Finset ℕ := by
  classical
  exact u.divisors.filter Eligible

theorem eligible_ne_one {d : ℕ} (h : Eligible d) : d≠1 := by
  cases h with
  | prime_power q j pq _ hj _ label =>
    rw [label]
    exact (Nat.one_lt_pow hj.ne' pq.one_lt).ne'
  | tower nonbase _ => exact nonbase
  | radical_tower nonbase _ _ => exact nonbase

theorem budget {a k u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 4≤k) (hu : Odd u) :
    u.divisors.card+1+(extra u).card ≤ (P.filter (fun p=>children P p=∅)).card := by
  classical
  apply of_mod_eleven pr bal seed (by omega) hu (filter_subset _ _)
    (fun h=>eligible_ne_one (mem_filter.mp h).2 rfl)
  intro d hd
  have eli : Eligible d := (mem_filter.mp hd).2
  cases eli with
  | prime_power q j pq oq hj mv label =>
    simpa only [label,prime_power_eq pq oq hj] using (ElevenPrimePowerResidues.residues hk pq oq hj mv).1
  | tower _ index =>
    have n5 : (2:ℕ)^k%5≠0 := fun h => (by decide : ¬5∣2)
      ((Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5)) (Nat.dvd_of_mod_eq_zero h))
    exact MixedCyclotomicEleven.tower_value_not_one index n5
  | radical_tower _ unit index =>
    have nonzero : (2^k*(d/radical d))%5≠0 := by
      intro hz
      rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp (Nat.dvd_of_mod_eq_zero hz) with h|h
      · exact (by decide : ¬5∣2) ((Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5)) h)
      · exact unit h
    rw [fibre_radical _ (Nat.pos_of_mem_divisors (mem_filter.mp hd).1),←pow_mul]
    exact MixedCyclotomicEleven.tower_value_not_one index nonzero

#print axioms budget
end MixedPrimePowerLeafBudget

/- When the odd multiplier is q*v, q is 4 mod 5 and the remaining primes
of the squarefree v move the fifth roots, every divisor containing q forks. -/
namespace MixedSquarefreeDivisorBudget
open Finset LargestChildForest MixedPrimePowerLeafBudget MixedCyclotomicEleven

private theorem index_of_set {q : ℕ} (pq : q.Prime) (inv : q%5=4) (S : Finset ℕ)
    (good : ∀r∈S,r.Prime ∧ r≠2 ∧ r≠q ∧ r%5≠1) :
    EligibleIndex (2*q*∏r∈S,r) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using EligibleIndex.seed pq (by intro eq; omega) (Fin.ext inv)
  | insert r S absent ih =>
    obtain ⟨pr,r2,rq,move⟩ := good r (mem_insert_self ..)
    have rest := fun t (ht : t∈S)=>good t (mem_insert_of_mem ht)
    have fresh : ¬r∣2*q*∏t∈S,t := by
      intro div
      rcases pr.dvd_mul.mp div with small|big
      · rcases pr.dvd_mul.mp small with h|h
        · exact r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
        · exact rq ((Nat.prime_dvd_prime_iff_eq pr pq).mp h)
      · obtain ⟨t,ht,hd⟩ := (pr.prime.dvd_finsetProd_iff id).mp big
        have same : r=t := (Nat.prime_dvd_prime_iff_eq pr (rest t ht).1).mp hd
        exact absent (by simpa [same] using ht)
    have step := EligibleIndex.step (ih rest) pr fresh (fun h=>move (congrArg Fin.val h))
    simpa only [prod_insert absent,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using step

theorem bound {a k q v : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*(q*v)))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*(q*v))*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 4≤k) (hv : Odd v)
    (pq : q.Prime) (inv : q%5=4) (sf : Squarefree v) (fresh : ¬q∣v)
    (moves : ∀r∈v.primeFactors,r%5≠1) :
    (q*v).divisors.card+1+v.divisors.card ≤ (P.filter (fun p=>children P p=∅)).card := by
  classical
  have oq : Odd q := pq.odd_of_ne_two (by intro eq; omega)
  have v0 : v≠0 := by obtain ⟨w,hw⟩ := hv; omega
  have sub : v.divisors.image (q*·)⊆extra (q*v) := by
    intro d hd
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
    obtain ⟨dv,_⟩ := Nat.mem_divisors.mp hb
    have sd := sf.squarefree_of_dvd dv
    have bp := Nat.pos_of_mem_divisors hb
    have index := index_of_set pq inv b.primeFactors (by
      intro r h
      obtain ⟨rr,rd,_⟩ := Nat.mem_primeFactors.mp h
      have rv := rd.trans dv
      have r2 : r≠2 := by
        intro eq
        subst r
        obtain ⟨w,hw⟩ := hv
        omega
      exact ⟨rr,r2,fun eq=>fresh (eq ▸ rv),moves _ (Nat.mem_primeFactors.mpr ⟨rr,rv,v0⟩)⟩)
    rw [Nat.prod_primeFactors_of_squarefree sd,Nat.mul_assoc] at index
    have nonbase : q*b≠1 := by
      intro e
      have h := dvd_mul_right q b
      rw [e] at h
      exact pq.not_dvd_one h
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left q dv,
      mul_ne_zero pq.ne_zero v0⟩,Eligible.tower nonbase index⟩
  have count := card_le_card sub
  rw [card_image_of_injective _ (mul_right_injective₀ pq.ne_zero)] at count
  have total := MixedPrimePowerLeafBudget.budget pr bal seed hk (oq.mul hv)
  omega

#print axioms bound
end MixedSquarefreeDivisorBudget


namespace MixedPrimePowerLeafBudget
open Finset LargestChildForest JointOuterInventory BinaryFibreFactorization

/-- The disjoint cyclotomic fibre ledger and the mandatory support share
one global leaf set, giving a direct restriction on the binary exponent. -/
theorem dyadic_bound {a k u : ℕ} {P D : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 3≤k) (hu : Odd u)
    (sub : D⊆u.divisors) (nobase : 1∉D) (move : ∀d∈D,fibre (257^(2^k)) d%11≠1)
    (c : Branch) (mandatory : mandatoryCore c⊆P) :
    u.divisors.card+1+D.card+K19CoreLeafBudget.reserve c ≤ a := by
  have low := of_mod_eleven pr bal seed hk hu sub nobase move
  have ha : 0<a := by
    by_contra! z
    have az : a=0 := by omega
    rw [az] at seed
    rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬257∣(2:ℕ)^0+1)] at seed
    contradiction
  exact (Nat.add_le_add_right low _).trans (K19CoreLeafBudget.branch_bound pr bal ha c mandatory)

#print axioms dyadic_bound
end MixedPrimePowerLeafBudget
