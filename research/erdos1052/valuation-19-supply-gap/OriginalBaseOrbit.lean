import OriginalRepeatedShiftGcd
import RepeatedBaseOrbitPhysical

/-! A large actual prime divisor in the present-1783 support, for every allowed repeated exponent. -/
namespace OriginalBaseOrbit
open Finset OriginalRepeatedShiftGcd LargestChildForest RepeatedPhysicalWeight RepeatedSource257
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3 (exclude_seed_multiple seed_valuation)
theorem large {n k u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=2^k*u) (hu : Odd u) (core : H3Floor.core⊆ordinary n) :
    ∃p : ℕ,p.Prime ∧ p∣n ∧ p∣((257^(2^k)+1)/2) ∧ ¬257∣p+1 ∧ 2*10^13<p := by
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
  have hk : 8≤k := by
    by_contra! bad
    have dv := (show 2^(k+1)∣1024 from pow_dvd_pow 2 (by omega : k+1≤10)).trans d1024
    rw [exp,pow_succ] at dv
    have even := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<(2:ℕ)^k) dv
    obtain ⟨w,hw⟩ := hu
    omega
  have balance : (2^n.factorization 2+1)*(1+257^(2^k*u))*(∏p∈P,(p+1)) =
      2^(n.factorization 2+1)*257^(2^k*u)*(∏p∈P,p) := by simpa [←exp,P,ordinary,Finset.prod_filter] using bal
  have pos : 0<(2:ℕ)^k := by positivity
  have up : 0<u := by obtain ⟨w,h⟩:=hu;omega
  obtain ⟨eq,gt,od,nz,dv⟩ := base_source pos hu
  have G := RepeatedDivisorForest.actual pr balance (Nat.mul_pos pos up) seed dv od nz gt
  obtain ⟨p,hp,free,big⟩ := RepeatedBaseOrbit.base_large hk pr balance core
    (Finset.filter_subset _ _ : descendants P ((257^(2^k)+1)/2)⊆P) eq G
  obtain ⟨pm,pd⟩ := mem_filter.mp hp
  have mem := (mem_filter.mp pm).1
  have pp := (pr p mem).1
  have two : 2∣p+1 := by have := pp.odd_of_ne_two (pr p mem).2.1; obtain ⟨w,h⟩:=this;omega
  have fc := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp two
  have fac : 2≤2^(p+1).factorization 2 := by
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) fc
  have coeff : 2≤2^(p+1).factorization 2*257^(p+1).factorization 257 :=
    fac.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have shift := G.shift_product p pm
  change 10^13<supply (descendants P ((257^(2^k)+1)/2)) p at big
  have bound := Nat.mul_le_mul_right (supply (descendants P ((257^(2^k)+1)/2)) p) coeff
  change p+1=_*supply (descendants P ((257^(2^k)+1)/2)) p at shift
  exact ⟨p,pp,Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp mem).1),pd,free,by omega⟩
#print axioms large
end OriginalBaseOrbit
