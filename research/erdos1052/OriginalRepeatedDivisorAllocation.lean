import RepeatedDivisorCostBundle
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3
import UniversalTenAudit

/-! The three-support split and its small-exponent preliminaries are the
public proofs of RainRat and Rob257 assembled in UniversalTenAudit. -/
namespace OriginalRepeatedDivisorAllocation
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2
  (five_mem five_requires_seven below_sixty_five support_mem_of_balance)


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3
  (exclude_seed_multiple seed_valuation)

set_option maxHeartbeats 2000000 in
theorem bound {n k u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=2^k*u) (hu : Odd u) : 8206*u.divisors.card≤n.factorization 2+1 := by
  classical
  have d1024 : 1024∣n.factorization 257 := Fixed257RepeatedResidues.official_exponent hn rep
  have floor := Fixed257BinaryExponent.binary_floor hn rep
  have a40 : 40 ≤ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact (by decide : 40 ≤ 1208).trans floor
  have a64 := (by decide : 64 ≤ 1208).trans floor
  obtain ⟨zd,simple⟩ := simple_of_unique_repeated hn.2.ne' rep
  have zp : Nat.Prime 257 := by norm_num
  obtain ⟨pp,bal⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨zp,zd,hn.2.ne'⟩) (by decide) simple
  let P := (n.primeFactors.erase 2).filter (fun p=>p∉({257}:Finset ℕ))
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at pp
  have ordinary {p : ℕ} (pr : p.Prime) (p2 : p ≠ 2) (pz : p ≠ 257) (hd : p ∣ n) : p ∈ P :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pr,hd,hn.2.ne'⟩⟩,by simpa using pz⟩
  have dvd' {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hp).1)
  have he2 : 2 ≤ n.factorization 257 :=
    (zp.pow_dvd_iff_le_factorization hn.2.ne').mp ((rep 257).mpr rfl).2.2
  have e1024 := Nat.le_of_dvd ((by decide : 0 < 2).trans_le he2) d1024
  have a11 := (by decide : 11 ≤ 40).trans a40
  have h5 := five_mem pp bal a11 he2
  have h7 := five_requires_seven pp bal a11 he2 h5
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ n.factorization 257 → c ∈ ({257}:Finset ℕ) :=
    fun c hc hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc zp).mp (hc.dvd_of_dvd_pow hd))
  have h3 := (facts pp hK bal).1 3 Nat.prime_three (by decide) (by decide) 5 h5 (by decide)
  have no13 : 13 ∉ P := by
    intro h13
    have no19 : 19 ∉ P := fun h19 => (by decide : 19 ∉ ({3,5,7,13}:Finset ℕ))
      (below_sixty_five pp zp bal h3 h5 h7 h13 h19 (by decide))
    exact OMA.Proof257No19No31.solve_h3_r2_h1 pp ((by decide : 24 ≤ 40).trans a40)
      ((by decide : 4 ≤ 1024).trans e1024) bal h3 h5 h7 h13 no19
  have alt := (support_mem_of_balance pp bal a11 he2).resolve_left no13
  obtain ⟨_,d19,d31,d223,split⟩ := OMA.Rob257Support.original_support n hn rep
    (Nat.mod_eq_zero_of_dvd ((by decide : 32 ∣ 1024).trans d1024))
    (Fixed257BinaryExponent.residue hn rep) (dvd' h3) (dvd' h5) (dvd' h7)
    (fun hd => no13 (ordinary (by norm_num) (by decide) (by decide) hd))
    (alt.imp dvd' dvd') a64
  have h19 := ordinary (p := 19) (by norm_num) (by decide) (by decide) d19
  have h31 := ordinary (p := 31) (by norm_num) (by decide) (by decide) d31
  have h223 := ordinary (p := 223) (by norm_num) (by decide) (by decide) d223
  have core : ∃ c, JointOuterInventory.mandatoryCore c ⊆ P := by
    rcases split with ⟨d607,d3967 | d4111⟩ | ⟨d991,d1783,d4111⟩
    · refine ⟨.split3967,?_⟩
      simp only [JointOuterInventory.mandatoryCore,insert_subset_iff,singleton_subset_iff]
      exact ⟨h3,h5,h19,ordinary (by norm_num) (by decide) (by decide) d607,h7,h223,h31,
        ordinary (by norm_num) (by decide) (by decide) d3967⟩
    · refine ⟨.split4111,?_⟩
      simp only [JointOuterInventory.mandatoryCore,insert_subset_iff,singleton_subset_iff]
      exact ⟨h3,h5,h19,ordinary (by norm_num) (by decide) (by decide) d607,h7,h223,h31,
        ordinary (by norm_num) (by decide) (by decide) d4111⟩
    · refine ⟨.present1783,?_⟩
      simp only [JointOuterInventory.mandatoryCore,insert_subset_iff,singleton_subset_iff]
      exact ⟨h3,h5,h19,h7,h223,ordinary (by norm_num) (by decide) (by decide) d1783,h31,
        ordinary (by norm_num) (by decide) (by decide) d991,ordinary (by norm_num) (by decide) (by decide) d4111⟩
  obtain ⟨c,hc⟩ := core
  have pr (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 ∧ p≠257 :=
    ⟨(pp p hp).1,(pp p hp).2,by simpa using (mem_filter.mp hp).2⟩
  have reject := JointSearch.all_cores_exclude_ten c pr bal hc
  have k6 : 6≤k := by
    by_contra! small
    have d := d1024
    obtain ⟨v,hv⟩ := hu
    rw [exp,hv] at d
    clear * - small d
    interval_cases k <;> norm_num at d <;> omega
  have res : n.factorization 2%16=8 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact Fixed257BinaryExponent.residue hn rep
  obtain ⟨_,root,unique,_⟩ := facts pp hK bal
  have none := exclude_seed_multiple (P:=P) res
    (fun p pc p2 pz=>root p pc p2 (by simpa only [mem_singleton] using pz))
    (unique 3 (by decide) (by decide) (by decide))
  have seed := seed_valuation res none
  apply RepeatedDivisorCostGlobal.budget pr _ seed k6 hu a40 reject
  simpa only [←exp] using bal

theorem binary_floor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257) : 8216≤n.factorization 2 := by
  have zp : Nat.Prime 257 := by norm_num
  have e := (zp.pow_dvd_iff_le_factorization hn.2.ne').mp ((rep 257).mpr rfl).2.2
  obtain ⟨k,u,hu,decomp⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n.factorization 257≠0)
  have floor := bound hn rep decomp hu
  have uz : u≠0 := by obtain ⟨v,h⟩ := hu;omega
  have one : 1∈u.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,uz⟩
  have nonempty := Finset.card_pos.mpr (show u.divisors.Nonempty from ⟨1,one⟩)
  have r : n.factorization 2%16=8 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact Fixed257BinaryExponent.residue hn rep
  omega

theorem pure_power_or_large {n k u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=2^k*u) (hu : Odd u) : u=1 ∨ 16424≤n.factorization 2 := by
  by_cases one : u=1
  · exact Or.inl one
  right
  have uz : u≠0 := by obtain ⟨v,h⟩ := hu;omega
  have divOne : 1∈u.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,uz⟩
  have self : u∈u.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,uz⟩
  have many := Finset.one_lt_card.mpr ⟨u,self,1,divOne,one⟩
  have total := bound hn rep exp hu
  have r : n.factorization 2%16=8 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact Fixed257BinaryExponent.residue hn rep
  omega

#print axioms pure_power_or_large
#print axioms bound
#print axioms binary_floor
end OriginalRepeatedDivisorAllocation
