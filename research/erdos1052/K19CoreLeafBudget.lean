import BaseAndPrimePowerLeafBudget
import SharpBinaryAllocationWide
import LargestChildForest
import JointOuterBalanceCases

/-! For a unitary-perfect candidate with sole repeated odd prime 257, let
`a` be its dyadic valuation and write its 257 valuation as `2^k*u`, with `u`
odd. When `k ≥ 4`, each odd prime power `q^m ∣ u` with `q` congruent to 2,
3, or 4 modulo 5 forces `2*(m+1)` ordinary leaves. The mandatory support
uses part of the dyadic valuation even at nonterminal vertices. Accounting
for the two costs gives `2*m+29 ≤ a` for the 3967 arm, `2*m+25 ≤ a` for the
4111-and-607 arm, and `2*m+28 ≤ a` for the 1783 arm. -/
namespace K19CoreLeafBudget
open Finset LargestChildForest JointOuterInventory

def leaves (S : Finset ℕ) := S.filter (fun p=>children S p=∅)
def weight (p : ℕ) := (p+1).factorization 2

theorem global {a e : ℕ} {P C : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (ha : 0 < a) (sub : C⊆P) {d : ℕ} (reserve : (leaves C).card+d≤∑p∈C,weight p) :
    (leaves P).card+d≤a := by
  classical
  have all := SharpBinaryAllocationWide.dyadic_budget pr bal ha
  change ∑p∈P,weight p=a at all
  have split := sum_sdiff sub (f:=weight)
  have lower : (P\C).card ≤ ∑p∈P\C,weight p := by
    calc
      _ = ∑p∈P\C,(1:ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        have facts := pr p (mem_sdiff.mp hp).1
        obtain ⟨k,hk⟩ := facts.1.odd_of_ne_two facts.2.1
        apply (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp
        exact ⟨k+1,by omega⟩
  have inside : leaves P⊆(P\C) ∪ leaves C := by
    intro p hp
    obtain ⟨pp,empty⟩ := mem_filter.mp hp
    by_cases member : p∈C
    · refine mem_union.mpr (Or.inr (mem_filter.mpr ⟨member,?_⟩))
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      have m := mem_filter.mp hq
      have full : q∈children P p := mem_filter.mpr ⟨sub m.1,m.2⟩
      simp [empty] at full
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨pp,member⟩))
  have counted := (card_le_card inside).trans (card_union_le _ _)
  omega

def reserve : Branch → ℕ
  | .split3967 => 27
  | .split4111 => 23
  | .present1783 => 26

theorem core_cost (c : Branch) :
    (leaves (mandatoryCore c)).card+reserve c ≤ ∑p∈mandatoryCore c,weight p := by
  cases c <;> decide +kernel

theorem branch_bound {a e : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (ha : 0 < a) (c : Branch) (mandatory : mandatoryCore c⊆P) :
    (leaves P).card+reserve c≤a := global pr bal ha mandatory (core_cost c)

/-- A prime-power divisor of the odd multiplier spends two leaves at each
layer, two in the base, and the fixed core's additional dyadic cost. -/
theorem prime_power_restriction {a k q m u : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 4 ≤ k)
    (pq : q.Prime) (odd : Odd q) (hu : Odd u) (power : q^m∣u)
    (eligible : q%5=2 ∨ q%5=3 ∨ q%5=4) (c : Branch) (mandatory : mandatoryCore c⊆P) :
    2*(m+1)+reserve c ≤ a := by
  have ha : 0 < a := by
    by_contra! z
    have az : a=0 := by omega
    rw [az] at seed
    rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬257∣(2:ℕ)^0+1)] at seed
    contradiction
  have low := BaseAndPrimePowerLeafBudget.budget pr bal seed hk pq odd hu power eligible
  exact (Nat.add_le_add_right low (reserve c)).trans (branch_bound pr bal ha c mandatory)

#print axioms prime_power_restriction
#print axioms branch_bound
end K19CoreLeafBudget
