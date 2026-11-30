import RepeatedRootSupplyCensus
import OriginalRepeatedDivisorAllocation
import OrdinaryShiftGcd

/-! Distinct large, pairwise coprime shift gcds on the original candidate integer. -/
namespace OriginalRepeatedShiftGcd
open Finset RepeatedPhysicalWeight MixedFibreLeafCensus
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3 (exclude_seed_multiple seed_valuation)

def ordinary (n : ℕ) := (n.primeFactors.erase 2).filter (fun p=>p∉({257}:Finset ℕ))
def squarefreePart (n : ℕ) := ∏p∈ordinary n,p

theorem census {n k u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=2^k*u) (hu : Odd u) :
    ∃ f : ℕ→ℕ, Set.InjOn f (u.divisors : Set ℕ) ∧
      (∀d∈u.divisors, (f d).Prime ∧ f d∣n ∧ f d∣src (257^(2^k)) d ∧
        2^k < (f d+1).gcd (squarefreePart n)) ∧
      (u.divisors : Set ℕ).Pairwise (fun i j=>
        ((f i+1).gcd (squarefreePart n)).Coprime ((f j+1).gcd (squarefreePart n))) := by
  classical
  have d1024 := Fixed257RepeatedResidues.official_exponent hn rep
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
  have hk : 1≤k := by
    by_contra! small
    have eq : k=0 := by omega
    obtain ⟨v,hv⟩ := hu
    rw [exp,eq,hv] at d1024
    norm_num at d1024
    omega
  have balance : (2^n.factorization 2+1)*(1+257^(2^k*u))*(∏p∈P,(p+1)) =
      2^(n.factorization 2+1)*257^(2^k*u)*(∏p∈P,p) := by simpa [←exp,P,ordinary,Finset.prod_filter] using bal
  obtain ⟨f,inj,each⟩ := RepeatedRootSupplyCensus.original pr balance seed hk hu
  have value (p) : (p+1).gcd (squarefreePart n) = supply P p :=
    OrdinaryShiftGcd.factors P (p+1) (fun q h=>(pr q h).1)
  refine ⟨f,inj,?_,?_⟩
  · intro d hd
    obtain ⟨mem,dv,large⟩ := each d hd
    exact ⟨(pr _ mem).1,Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp mem).1),
      dv,value (f d) ▸ large⟩
  · intro i hi j hj ne
    apply OrdinaryShiftGcd.coprime (P:=P) (fun q h=>(pr q h).1)
    intro q hq di dj
    obtain ⟨qp,q2,qz⟩ := pr q hq
    have eq := unique q qp q2 (by simpa only [mem_singleton] using qz)
      (f i) (each i hi).1 (f j) (each j hj).1 di dj
    exact ne (inj hi hj eq)
#print axioms census
end OriginalRepeatedShiftGcd
