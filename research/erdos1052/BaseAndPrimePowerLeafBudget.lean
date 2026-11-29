import RepeatedSourceDisjoint
import PrimePowerLayerCoprime

/-! Disjointness of the generalized Fermat base with all later prime-power
layers gives two further leaves in the actual ordinary support. -/
namespace BaseAndPrimePowerLeafBudget
set_option maxRecDepth 6000
open Finset ElevenPrimePowerResidues RepeatedSource257 LargestChildForest ActualPrimePowerSourceLeaves PrimePowerLayerCoprime

def base (k : ℕ) := (257^(2^k)+1)/2

theorem base_pair_dvd {k q j u : ℕ} (odd : Odd q) (hj : 0 < j) (hu : Odd u) (power : q^j∣u) :
    base k * fibre k q j ∣ 1+257^(2^k*u) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have h := (base_source (t:=2^k) (u:=1) (by positivity) (by decide)).1
  have small : base k ∣ level k q 0 := by
    refine ⟨2,?_⟩
    simpa only [base,level,pow_zero,pow_one,Nat.mul_comm _ 2] using h.symm
  have pre := small.trans (level_dvd odd (Nat.zero_le t))
  have pair := Nat.mul_dvd_mul_right pre (fibre k q (t+1))
  rw [Nat.mul_comm (level k q t),layer_product odd] at pair
  obtain ⟨w,rfl⟩ := power
  apply pair.trans
  rw [pow_mul,pow_mul,Nat.add_comm 1]
  simpa only [level,one_pow] using (Nat.odd_mul.mp hu).2.nat_add_dvd_pow_add_pow ((257^(2^k))^(q^(t+1))) 1

theorem base_coprime {a k q j u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (hk : 4 ≤ k) (pq : q.Prime) (odd : Odd q) (hj : 0 < j) (hu : Odd u) (power : q^j∣u)
    (branch : q%5=2 ∨ q%5=3 ∨ q%5=4) : (base k).Coprime (fibre k q j) := by
  obtain ⟨_,bl,bo,bz,_⟩ := base_source (t:=2^k) (by positivity) hu
  change 1 < base k at bl
  change ¬2∣base k at bo
  change ¬257∣base k at bz
  obtain ⟨c,r,d⟩ := residues hk pq odd hj (by tauto)
  have fl : 1 < fibre k q j := by omega
  apply Nat.coprime_of_squarefree_mul
  apply (ordinary_source pr bal (base_pair_dvd (k:=k) odd hj hu power) _ _ (by nlinarith)).1
  · exact fun h => (Nat.prime_two.dvd_mul.mp h).elim bo (not_two fl d)
  · exact fun h => ((show Nat.Prime 257 by norm_num).dvd_mul.mp h).elim bz (not_257 r)

theorem budget {a k q m u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 4 ≤ k) (pq : q.Prime) (odd : Odd q)
    (hu : Odd u) (power : q^m∣u) (branch : q%5=2 ∨ q%5=3 ∨ q%5=4) :
    2*(m+1) ≤ (P.filter (fun p=>children P p=∅)).card := by
  classical
  let D := range (m+1)
  let H := fun i => if i=0 then base k else fibre k q i
  have pwr {i : ℕ} (hi : i∈D) : q^i∣u := (pow_dvd_pow q (Nat.le_of_lt_succ (mem_range.mp hi))).trans power
  obtain ⟨eq,bl,bo,bz,bd⟩ := base_source (t:=2^k) (by positivity) hu
  change 2*base k = 257^(2^k)+1 at eq
  change 1 < base k at bl
  change ¬2∣base k at bo
  change ¬257∣base k at bz
  change base k ∣ 1+257^(2^k*u) at bd
  have div {i : ℕ} (hi : i∈D) : H i ∣ 1+257^(2^k*u) := by
    by_cases z : i=0
    · simpa [H,z] using bd
    · simpa [H,z] using source_divides (k:=k) odd (Nat.pos_of_ne_zero z) hu (pwr hi)
  have ordered {i j : ℕ} (hi : i∈D) (hj : j∈D) (lt : i < j) : (H i).Coprime (H j) := by
    have jp : 0 < j := by omega
    by_cases z : i=0
    · simpa [H,z,jp.ne'] using base_coprime pr bal hk pq odd jp hu (pwr hj) branch
    · simpa [H,z,jp.ne'] using PrimePowerLayerCoprime.coprime pr bal hk pq odd (Nat.pos_of_ne_zero z) lt hu (pwr hj) branch
  have co : (D : Set ℕ).Pairwise (fun i j=>(H i).Coprime (H j)) := by
    intro i hi j hj ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ordered hi hj lt
    · exact (ordered hj hi gt).symm
  have bound := RepeatedSourceDisjoint.leaf_budget D H pr bal (fun _ h=>div h) co
  apply le_trans _ bound
  calc
    2*(m+1) = ∑i∈D,(2:ℕ) := by simp [D,Nat.mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      by_cases z : i=0
      · have he : 0 < 2^k*u := Nat.mul_pos (by positivity) (by obtain ⟨s,hs⟩ := hu; omega)
        have G := RepeatedDivisorForest.actual pr bal he seed bd bo bz bl
        simpa only [H,if_pos z] using RepeatedBaseElevenFork.two_leaves G (by omega : 1 ≤ k) eq
      · simpa only [H,if_neg z] using actual_two_leaves pr bal seed hk pq odd (Nat.pos_of_ne_zero z) hu (pwr hi) (by tauto)

#print axioms base_coprime
#print axioms budget
end BaseAndPrimePowerLeafBudget
