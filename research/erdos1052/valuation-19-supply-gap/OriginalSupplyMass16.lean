import OriginalRepeatedShiftGcd
import K16SupplyDivisors
import OriginalRepeatedSupplyMass

/-! A large actual prime divisor in the present-1783 support, for every allowed repeated exponent. -/
namespace OriginalSupplyMass16
open Finset OriginalRepeatedShiftGcd LargestChildForest RepeatedPhysicalWeight RepeatedSource257
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3 (exclude_seed_multiple seed_valuation)
theorem mass {n k u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=2^k*u) (hu : Odd u) (core : H3Floor.core⊆ordinary n)
    (hk : 16 ≤ k) : (10^13+1)^u.divisors.card ≤ squarefreePart n := by
  classical
  have d1024 : 1024∣n.factorization 257 := Fixed257RepeatedResidues.official_exponent hn rep
  obtain ⟨zd,simple⟩ := simple_of_unique_repeated hn.2.ne' rep
  have zp : Nat.Prime 257 := by norm_num
  obtain ⟨pp,bal⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨zp,zd,hn.2.ne'⟩) (by decide) simple
  let P := ordinary n
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at pp
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ n.factorization 257 → c ∈ ({257}:Finset ℕ) :=
    fun c hc hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc zp).mp (hc.dvd_of_dvd_pow hd))
  have pr (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 ∧ p≠257 :=
    ⟨(pp p hp).1,(pp p hp).2,by simpa using (mem_filter.mp hp).2⟩
  have res : n.factorization 2%16=8 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact Fixed257BinaryExponent.residue hn rep
  obtain ⟨_,root,unique,_⟩ := facts pp hK bal
  have none := exclude_seed_multiple (P:=P) res
    (fun p pc p2 pz=>root p pc p2 (by simpa only [mem_singleton] using pz))
    (unique 3 (by decide) (by decide) (by decide))
  have seed := seed_valuation res none
  have balance : (2^n.factorization 2+1)*(1+257^(2^k*u))*(∏p∈P,(p+1)) =
      2^(n.factorization 2+1)*257^(2^k*u)*(∏p∈P,p) := by simpa [←exp,P,ordinary,Finset.prod_filter] using bal
  obtain ⟨f,inj,each⟩ := K17SupplyBand.original16 pr balance seed core hk hu
  let g := fun i=>(f i+1).gcd (squarefreePart n)
  have value (i) : g i = supply P (f i) := OrdinaryShiftGcd.factors P _ (fun q h=>(pr q h).1)
  have pair : (u.divisors : Set ℕ).Pairwise (fun i j=>(g i).Coprime (g j)) := by
    intro i hi j hj ne
    apply OrdinaryShiftGcd.coprime (P:=P) (fun q h=>(pr q h).1)
    intro q hq di dj
    obtain ⟨qp,q2,qz⟩ := pr q hq
    have eq := unique q qp q2 (by simpa only [mem_singleton] using qz)
      (f i) (each i hi).1 (f j) (each j hj).1 di dj
    exact ne (inj hi hj eq)
  have pos : 0<squarefreePart n := Finset.prod_pos (fun p hp=>
    (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hp).1)).pos)
  apply OriginalRepeatedSupplyMass.product_bound pos pair
  intro i hi
  exact ⟨(value i) ▸ (each i hi).2.2, Nat.gcd_dvd_right _ _⟩
#print axioms mass
end OriginalSupplyMass16
