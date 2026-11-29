import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R4
import Joint1783Window
import JointOtherArmsAudit
import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Induction

/-!
A support refinement for the 13-absent branch with repeated odd prime 257.
Credit: @RobVanProd

Separate the finite prime-support theorem from the remaining uniform bound.
For sufficiently large 2-adic exponent, the 607 family must contain 3967 or
4111, while the 991 family must contain both 1783 and 4111.

The support statement also retains the exponent lift and the forced primes
19, 31 and 223 from @wtho704's work on this branch (desk note 223286).
The smaller 2-adic exponents are absorbed by the bound 63 in main.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2

/-- The strengthened support classification for exponents at least 64. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 → padicValNat 2 n % 16 = 8 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬13 ∣ n → (19 ∣ n ∨ 31 ∣ n) →
    64 ≤ padicValNat 2 n →
    n.factorization 257 % 1024 = 0 ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧
      ((607 ∣ n ∧ (3967 ∣ n ∨ 4111 ∣ n)) ∨
        (991 ∣ n ∧ 1783 ∣ n ∧ 4111 ∣ n))

/-- Bound the exponent on the strengthened prime-support families. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 1024 = 0 → padicValNat 2 n % 16 = 8 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬13 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n →
    ((607 ∣ n ∧ (3967 ∣ n ∨ 4111 ∣ n)) ∨
      (991 ∣ n ∧ 1783 ∣ n ∧ 4111 ∣ n)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2.H2 := by
  rintro hsupport ⟨A, hA⟩
  refine ⟨max 63 A, ?_⟩
  intro n hn hS he hm h3 h5 h7 h13 halt
  by_cases ha : 64 ≤ padicValNat 2 n
  · obtain ⟨he1024, h19, h31, h223, hcases⟩ :=
      hsupport n hn hS he hm h3 h5 h7 h13 halt ha
    exact (hA n hn hS he1024 hm h3 h5 h7 h13 h19 h31 h223 hcases).trans
      (le_max_right 63 A)
  · exact (by omega : padicValNat 2 n ≤ 63).trans (le_max_left 63 A)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2


namespace JointSearch
open Finset

/-- Each possible prime support excludes a source window at the first dyadic layer. -/
theorem all_cores_exclude_ten (c : JointOuterInventory.Branch) {P : Finset ℕ} {a e : ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (bal : (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1))=2^(a+1)*257^e*(∏ p ∈ P, p))
    (core : JointOuterInventory.mandatoryCore c ⊆ P) : ¬RepeatedSource257.HasLayerTenWindow P := by
  cases c with
  | split3967 => exact Arm3967.no_integer_window hp bal core
  | split4111 => exact Arm4111.no_integer_window hp bal core
  | present1783 => exact Arm1783.no_integer_window hp bal core

end JointSearch
/-! The 257-exponent divisibility and the three-adic supply argument use @adammcarter’s public balance lemmas. The large-exponent 5 requirement is @jacklarmer’s PR 40289. The Fermat prime and the exceptional 2 modulo 4 bound are @aroth01’s PR 33850. -/
namespace Fixed257RepeatedResidues
open Finset
set_option maxHeartbeats 2000000 in
private theorem residue_factor (w : ℕ) : w%3=2 → ∃ p : ℕ, p.Prime ∧ p∣w ∧ p%3=2 := by
  induction w using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a prime ih =>
    intro rem
    by_cases hp : p%3=2
    · exact ⟨p,prime,dvd_mul_right _ _,hp⟩
    have ha : a%3=2 := by
      by_contra hn
      have small := Nat.mul_le_mul (show p%3≤1 by omega) (show a%3≤1 by omega)
      rw [Nat.mul_mod] at rem
      omega
    obtain ⟨q,hq,dq,rq⟩ := ih ha
    exact ⟨q,hq,dvd_mul_of_dvd_right dq _,rq⟩



set_option maxHeartbeats 2000000 in
theorem exponent_multiple {a e : ℕ} {P : Finset ℕ} (even : Even e)
    (pr : ∀ p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    1024∣e := by
  by_cases ez : e=0
  · simp [ez]
  have hz : Nat.Prime 257 := by norm_num
  have pp : ∀ p∈P,p.Prime ∧ p≠2 := fun p h => ⟨(pr p h).1,(pr p h).2.1⟩
  have core (r : ℕ) (rp : r.Prime) (rd : r∣257^e) : r∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp hz).mp (rp.dvd_of_dvd_pow rd))
  obtain ⟨shift,_,own,_,_,square,root,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts pp core bal
  have notz : ¬257∣1+257^e := by
    have d := dvd_pow_self 257 ez
    omega
  have rem4 : (1+257^e)%4=2 := by
    have h := (show (257:ℕ) ≡ 1 [MOD 4] by decide).pow e
    simp only [one_pow] at h
    rw [Nat.add_mod,show 257^e%4=1%4 from h]
  have rem3 : (1+257^e)%3=2 := by
    obtain ⟨i,ei⟩ := even
    have h := (show (257:ℕ)^2 ≡ 1 [MOD 3] by decide).pow i
    simp only [one_pow] at h
    change (257^2)^i%3=1%3 at h
    rw [show e=2*i by omega,pow_mul,Nat.add_mod,h] <;> decide
  have roots (p : ℕ) (hp : p.Prime) (p2 : p≠2) (r : p%3=2) : ¬p∣1+257^e := by
    intro dp
    have pz : p≠257 := fun h => notz (h ▸ dp)
    have two : 2∣1+257^e := by omega
    obtain ⟨y,eq⟩ := ((Nat.coprime_primes Nat.prime_two hp).mpr p2.symm).mul_dvd_of_dvd_of_dvd two dp
    have yr : y%3=2 := by
      rw [eq,Nat.mul_mod,Nat.mul_mod 2 p,r] at rem3
      norm_num at rem3
      omega
    obtain ⟨q,qp,dq,qr⟩ := residue_factor y yr
    have qd : q∣1+257^e := eq ▸ dvd_mul_of_dvd_right dq _
    have q2 : q≠2 := by
      intro h
      obtain ⟨t,et⟩ := h ▸ dq
      have four : 4∣1+257^e := ⟨p*t,by rw [eq,et]; ring⟩
      omega
    have qz : q≠257 := fun h => notz (h ▸ qd)
    have same := own 3 (by decide) (by decide) (by decide)
      q (root q qp q2 (by simpa using qz) qd) p (root p hp p2 (by simpa using pz) dp) (by omega) (by omega)
    subst q
    have dbl : p*p∣1+257^e := eq ▸ Nat.mul_dvd_mul (dvd_mul_left p 2) dq
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.S_sq pp core bal hp p2 (by simpa using pz) ((dvd_mul_of_dvd_right dbl _).mul_right _)
  have lift (k p : ℕ) (fv : p∣257^k+1) (u : ℕ) (ou : Odd u) (split : e=k*u) : p∣1+257^e := by
    rw [split,pow_mul,Nat.add_comm 1]
    exact fv.trans (by simpa using ou.nat_add_dvd_pow_add_pow ((257:ℕ)^k) 1)
  have d2 : 2∣e := even.two_dvd
  have d4 : 4∣e := by
    by_contra bad
    obtain ⟨u,hu⟩ := d2
    have ou : Odd u := Nat.odd_iff.mpr (by omega)
    have dv := lift 2 5 (by decide +kernel) u ou hu
    exact roots 5 (by norm_num) (by decide) (by decide) dv
  have d8 : 8∣e := by
    by_contra bad
    obtain ⟨u,hu⟩ := d4
    have ou : Odd u := Nat.odd_iff.mpr (by omega)
    have dv := lift 4 17 (by decide +kernel) u ou hu
    exact roots 17 (by norm_num) (by decide) (by decide) dv
  have d16 : 16∣e := by
    by_contra bad
    obtain ⟨u,hu⟩ := d8
    have ou : Odd u := Nat.odd_iff.mpr (by omega)
    have dv := lift 8 1601 (by decide +kernel) u ou hu
    exact roots 1601 (by norm_num) (by decide) (by decide) dv
  have d32 : 32∣e := by
    by_contra bad
    obtain ⟨u,hu⟩ := d16
    have ou : Odd u := Nat.odd_iff.mpr (by omega)
    have dv := lift 16 97 (by decide +kernel) u ou hu
    have rp := root 97 (by norm_num) (by decide) (by decide) dv
    exact square 7 (by decide) (by decide) (by decide) 97 rp (by decide)
  have d64 : 64∣e := by
    by_contra bad
    obtain ⟨u,hu⟩ := d32
    have ou : Odd u := Nat.odd_iff.mpr (by omega)
    have dv := lift 32 80897 (by decide +kernel) u ou hu
    exact roots 80897 (by norm_num) (by decide) (by decide) dv
  have d128 : 128∣e := by
    by_contra bad
    obtain ⟨u,hu⟩ := d64
    have ou : Odd u := Nat.odd_iff.mpr (by omega)
    have dv := lift 64 769 (by decide +kernel) u ou hu
    have rp := root 769 (by norm_num) (by decide) (by decide) dv
    have r5 := shift 5 (by decide) (by decide) (by decide) 769 rp (by decide)
    have r11 := shift 11 (by decide) (by decide) (by decide) 769 rp (by decide)
    exact (by decide : (5:ℕ)≠11) (own 3 (by decide) (by decide) (by decide) 5 r5 11 r11 (by decide) (by decide))
  have d256 : 256∣e := by
    by_contra bad
    obtain ⟨u,hu⟩ := d128
    have ou : Odd u := Nat.odd_iff.mpr (by omega)
    have dv := lift 128 19978241 (by decide +kernel) u ou hu
    exact roots 19978241 (by norm_num) (by decide) (by decide) dv
  have d512 : 512∣e := by
    by_contra bad
    obtain ⟨u,hu⟩ := d256
    have ou : Odd u := Nat.odd_iff.mpr (by omega)
    have dv := lift 256 25601 (by decide +kernel) u ou hu
    exact roots 25601 (by norm_num) (by decide) (by decide) dv
  have d1024 : 1024∣e := by
    by_contra bad
    obtain ⟨u,hu⟩ := d512
    have ou : Odd u := Nat.odd_iff.mpr (by omega)
    have dv := lift 512 40961 (by decide +kernel) u ou hu
    exact roots 40961 (by norm_num) (by decide) (by decide) dv
  exact d1024
end Fixed257RepeatedResidues
namespace Fixed257RepeatedResidues
open Finset
set_option maxHeartbeats 2000000 in
/-- The repeated exponent cannot be odd: its own source contains both
3 and 43, whereas 43 forces 11 and supplies 3 a second time through 11. -/
theorem even_exponent {a e : ℕ} {P : Finset ℕ}
    (pr : ∀ p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : Even e := by
  by_contra ne
  have oe : Odd e := Nat.not_even_iff_odd.mp ne
  have base : 258 ∣ 1+257^e := by
    simpa only [one_pow,show (257:ℕ)+1=258 by decide,Nat.add_comm 1] using
      oe.nat_add_dvd_pow_add_pow (257:ℕ) 1
  have hz : Nat.Prime 257 := by norm_num
  have core (r : ℕ) (rp : r.Prime) (rd : r∣257^e) : r∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp hz).mp (rp.dvd_of_dvd_pow rd))
  obtain ⟨shift,_,_,_,_,_,root,noshift⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts (fun q h => ⟨(pr q h).1,(pr q h).2.1⟩) core bal
  have r43 := root 43 (by decide) (by decide) (by decide) ((by decide : 43∣258).trans base)
  have r11 := shift 11 (by decide) (by decide) (by decide) 43 r43 (by decide)
  exact noshift 3 (by decide) (by decide) (by decide) ((by decide : 3∣258).trans base) 11 r11 (by decide)
end Fixed257RepeatedResidues

namespace Fixed257RepeatedResidues
open Finset
set_option maxHeartbeats 2000000 in
theorem unconditional_1024 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    1024∣e := exponent_multiple (even_exponent pr bal) pr bal
end Fixed257RepeatedResidues


namespace Fixed257RepeatedResidues
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
set_option maxHeartbeats 2000000 in
/-- The actual unitary-perfect predicate with unique repeated odd prime 257
forces the 257 exponent to be a multiple of 1024. -/
theorem official_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) :
    1024 ∣ n.factorization 257 := by
  obtain ⟨zd,simple⟩ := simple_of_unique_repeated hn.2.ne' rep
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨pr,bal⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz,zd,hn.2.ne'⟩) (by decide) simple
  apply unconditional_1024 (P := (n.primeFactors.erase 2).filter (fun p => p∉({257}:Finset ℕ))) _ bal
  intro p hp
  exact ⟨(pr p hp).1,(pr p hp).2,by simpa using (mem_filter.mp hp).2⟩
end Fixed257RepeatedResidues

namespace Fixed257BinaryExponent
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (exists_fermat_prime amod4_dead_mid)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2 (five_mem)

private theorem reduce_seed {p k a : ℕ} (cycle : 2^k ≡ 1 [MOD p])
    (dv : p ∣ 2^a+1) : p ∣ 2^(a%k)+1 := by
  have eq : 2^a ≡ 2^(a%k) [MOD p] := calc
    2^a = 2^(a%k) * (2^k)^(a/k) := by rw [←pow_mul, ←pow_add, Nat.mod_add_div]
    _ ≡ 2^(a%k) * 1^(a/k) [MOD p] := (cycle.pow _).mul_left _
    _ = _ := by simp
  exact ((eq.add_right 1).dvd_iff (dvd_refl p)).mp dv

set_option maxRecDepth 20000 in
/-- When 257 is the unique repeated odd prime, every binary exponent at
least eleven is eight modulo sixteen. -/
theorem residue_of_eleven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=257)
    (large : 11 ≤ padicValNat 2 n) : padicValNat 2 n % 16 = 8 := by
  let a := padicValNat 2 n
  let e := n.factorization 257
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257}:Finset ℕ))
  change 11 ≤ a at large
  change a%16=8
  obtain ⟨hz,_,hzsq⟩ := (rep 257).mpr rfl
  have he : 2 ≤ e := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp hzsq
  obtain ⟨zd,simple⟩ := simple_of_unique_repeated hn.2.ne' rep
  obtain ⟨ordinary,bal⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz,zd,hn.2.ne'⟩) (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at bal
  change (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p) at bal
  change ∀ p∈P,p.Prime ∧ p≠2 at ordinary
  have h5 := five_mem ordinary bal large he
  have core (r : ℕ) (pr : r.Prime) (div : r∣257^e) : r∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr hz).mp (pr.dvd_of_dvd_pow div))
  obtain ⟨shift,seed,unique,sep,_,_,_,_⟩ := facts ordinary core bal
  have pinned (q : ℕ) (mem : q∈P) (rd : 3∣q+1) : q=5 :=
    unique 3 (by decide) (by decide) (by decide) q mem 5 h5 rd (by decide)
  have even : Even a := by
    by_contra h
    have odd := Nat.not_even_iff_odd.mp h
    have dv : 3∣2^a+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
    exact sep 3 (by decide) (by decide) (by decide) dv 5 h5 (by decide)
  obtain ⟨q,_,_,prime,q2,q3,qd,_⟩ := exists_fermat_prime (by omega : a≠0) even
  by_cases q257 : q=257
  · have dv : 257∣2^(a%16)+1 := reduce_seed (by decide : 2^16 ≡ 1 [MOD 257]) (q257 ▸ qd)
    have tab : ∀ t : Fin 16, 257∣2^t.val+1 → t.val=8 := by decide
    exact tab ⟨a%16,Nat.mod_lt _ (by decide)⟩ dv
  · have qm := seed q prime q2 (by simpa using q257) qd
    have q5 := pinned q qm (by omega)
    have dv : 5∣2^(a%4)+1 := reduce_seed (by decide : 2^4 ≡ 1 [MOD 5]) (q5 ▸ qd)
    have tab : ∀ t : Fin 4, 5∣2^t.val+1 → t.val=2 := by decide
    have a4 : a % 4 = 2 := tab ⟨a%4,Nat.mod_lt _ (by decide)⟩ dv
    have power := Fixed257RepeatedResidues.official_exponent hn rep
    have ed : 8∣n.factorization 257 := (by decide : 8∣1024).trans power
    have endA : a≤21 := amod4_dead_mid hn hz rep (Nat.mod_eq_zero_of_dvd ed) (by decide) a4
    have split : a=14 ∨ a=18 := by omega
    exfalso
    rcases split with h14|h18
    · have rd : 29∣2^a+1 := by rw [h14]; decide
      have mm := seed 29 (by norm_num) (by decide) (by decide) rd
      have := pinned 29 mm (by decide)
      omega
    · have rd : 109∣2^a+1 := by rw [h18]; decide
      have mm := seed 109 (by norm_num) (by decide) (by decide) rd
      have sm := shift 11 (by norm_num) (by decide) (by decide) 109 mm (by decide)
      have := pinned 11 sm (by decide)
      omega
end Fixed257BinaryExponent
namespace Fixed257BinaryExponent
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (balance_q)

private theorem saturated {a e : ℕ} {P S : Finset ℕ}
    (pp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (bal : (2^a+1)*(1+257^e)*(∏ p∈P,(p+1)) = 2^(a+1)*257^e*(∏ p∈P,p))
    (sub : S ⊆ P) (sat : (1+1/(2:ℚ)^a)*(∏ p∈S, (1+1/(p:ℚ))) = 2) : False := by
  let B := 1+1/(2:ℚ)^a
  let U := ∏ p∈S,(1+1/(p:ℚ))
  let V := ∏ p∈P,(1+1/(p:ℚ))
  let K := ((257^e:ℕ):ℚ)
  change B*U=2 at sat
  have hK : (0:ℚ)<K := by dsimp [K]; positivity
  have extra : (1:ℚ)<((1+257^e:ℕ):ℚ)/K := by
    rw [lt_div_iff₀ hK,one_mul,Nat.cast_add,Nat.cast_one]; dsimp [K]; linarith
  have positive : 0 ≤ B := by dsimp [B]; positivity
  have lim : U ≤ V := Finset.prod_le_prod_of_subset_of_one_le sub
    (fun _ _ => by positivity) (fun p _ _ => le_add_of_nonneg_right (by positivity))
  have hv : 2 ≤ B*V := sat ▸ (mul_le_mul_of_nonneg_left lim positive)
  have eq := balance_q pp (by positivity : 0 < (257:ℕ)^e) bal
  change B * (((1+257^e:ℕ):ℚ)/K) * V = 2 at eq
  have bad := mul_lt_mul_of_pos_left extra (by linarith : 0 < B*V)
  nlinarith

private theorem small_residue {a e : ℕ} {P : Finset ℕ}
    (pp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (bal : (2^a+1)*(1+257^e)*(∏ p∈P,(p+1)) = 2^(a+1)*257^e*(∏ p∈P,p))
    (small : a ≤ 10) : a % 16 = 8 := by
  have core (r : ℕ) (pr : r.Prime) (dv : r ∣ 257^e) : r∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp (pr.dvd_of_dvd_pow dv))
  obtain ⟨shift,seed,_,sep,seedSq,shiftSq,_,_⟩ := facts pp core bal
  interval_cases a
  · exact (saturated (S:=∅) pp bal (empty_subset _) (by norm_num)).elim
  · have m3 := seed 3 (by decide) (by decide) (by decide) (by decide)
    exact (saturated (S:={3}) pp bal (by simpa using m3) (by norm_num)).elim
  · have m5 := seed 5 (by decide) (by decide) (by decide) (by decide)
    have m3 := shift 3 (by decide) (by decide) (by decide) 5 m5 (by decide)
    exact (saturated (S:={3,5}) pp bal (by simp [insert_subset_iff, m3, m5]) (by norm_num)).elim
  · exact (seedSq 3 (by decide) (by decide) (by decide) (by decide)).elim
  · have m17 := seed 17 (by decide) (by decide) (by decide) (by decide)
    exact (shiftSq 3 (by decide) (by decide) (by decide) 17 m17 (by decide)).elim
  · have m11 := seed 11 (by decide) (by decide) (by decide) (by decide)
    exact (sep 3 (by decide) (by decide) (by decide) (by decide) 11 m11 (by decide)).elim
  · have m5 := seed 5 (by decide) (by decide) (by decide) (by decide)
    have m13 := seed 13 (by decide) (by decide) (by decide) (by decide)
    have m3 := shift 3 (by decide) (by decide) (by decide) 5 m5 (by decide)
    have m7 := shift 7 (by decide) (by decide) (by decide) 13 m13 (by decide)
    exact (saturated (S:={3,5,7,13}) pp bal (by simp [insert_subset_iff, m3, m5, m7, m13]) (by norm_num)).elim
  · have m43 := seed 43 (by decide) (by decide) (by decide) (by decide)
    have m11 := shift 11 (by decide) (by decide) (by decide) 43 m43 (by decide)
    exact (sep 3 (by decide) (by decide) (by decide) (by decide) 11 m11 (by decide)).elim
  · decide
  · exact (seedSq 3 (by decide) (by decide) (by decide) (by decide)).elim
  · exact (seedSq 5 (by decide) (by decide) (by decide) (by decide)).elim

/-- Every unitary-perfect integer with sole repeated odd prime 257 has
binary exponent congruent to eight modulo sixteen. -/
theorem residue {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=257) : padicValNat 2 n % 16 = 8 := by
  by_cases large : 11 ≤ padicValNat 2 n
  · exact residue_of_eleven hn rep large
  obtain ⟨hz,_,_⟩ := (rep 257).mpr rfl
  obtain ⟨zd,simple⟩ := simple_of_unique_repeated hn.2.ne' rep
  obtain ⟨ordinary,bal⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz,zd,hn.2.ne'⟩) (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at bal
  exact small_residue ordinary bal (by omega)
end Fixed257BinaryExponent

namespace Fixed257BinaryExponent
/-- @CBaquero's restrictions give a lower bound of 1208 once the
now-unconditional congruences for the two exponents are supplied. -/
theorem binary_floor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=257) : 1208 ≤ padicValNat 2 n := by
  have ed : 32 ∣ n.factorization 257 :=
    (by decide : 32 ∣ 1024).trans (Fixed257RepeatedResidues.official_exponent hn rep)
  exact (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R4.restrict_exponent
    hn rep (Nat.mod_eq_zero_of_dvd ed) (residue hn rep)).1
end Fixed257BinaryExponent

/-! The original support alternatives are due to @jacklarmer, @RainRat, @wtho704
and @RobVanProd. The exponent bounds also use @aroth01 and @CBaquero. The
three new finite window exclusions and their combination here are due to @tctx. -/
namespace Universal257Exponent
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2
  (five_mem five_requires_seven below_sixty_five support_mem_of_balance)

private theorem odd_quotient {e : ℕ} (h : 1024 ∣ e) (hn : ¬2048 ∣ e) :
    ∃ u, Odd u ∧ e = 1024*u := by
  refine ⟨2*(e/2048)+1,⟨e/2048,rfl⟩,?_⟩
  omega

set_option maxHeartbeats 2000000 in
theorem bridge (rain : ∀ {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ha : 24 ≤ a) (he : 4 ≤ e)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h13P : 13 ∈ P) (h19nP : 19 ∉ P), False)
    (rob : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2.H1) {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q = 257) :
    2048 ∣ n.factorization 257 := by
  classical
  by_contra fails
  have d1024 := Fixed257RepeatedResidues.official_exponent hn rep
  obtain ⟨u,hu,eu⟩ := odd_quotient d1024 fails
  have floor := Fixed257BinaryExponent.binary_floor hn rep
  have a40 : 40 ≤ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact (by decide : 40 ≤ 1208).trans floor
  have a64 := (by decide : 64 ≤ 1208).trans floor
  have window := RepeatedSource257.official_layer_ten hn rep a40 hu eu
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
    exact rain pp ((by decide : 24 ≤ 40).trans a40)
      ((by decide : 4 ≤ 1024).trans e1024) bal h3 h5 h7 h13 no19
  have alt := (support_mem_of_balance pp bal a11 he2).resolve_left no13
  obtain ⟨_,d19,d31,d223,split⟩ := rob n hn rep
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
  exact JointSearch.all_cores_exclude_ten c (fun p hp=>⟨(pp p hp).1,(pp p hp).2,
    by simpa using (mem_filter.mp hp).2⟩) bal hc window
end Universal257Exponent

#print axioms Universal257Exponent.bridge

/-!
Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R2.H1.
Credit: @RainRat

For z = 257, 32 ∣ e, 3, 5, 7, 13 ∣ n and ¬ 19 ∣ n (¬ 31 ∣ n), we prove a ≤ 23.
Assumes 24 ≤ a for contradiction (and 4 ≤ e from 32 ∣ e and 2 ≤ e), uses
3 ∣ p + 1 → p = 5 from uniqueness of odd child suppliers, and closes the six
frontier leaves (on 79, 103, 127, 631, 1663) via master_gen, mersenne_bound,
fiber_bound, zleaf_bound, M_up lower bounds, and kernel-checked child witnesses.
-/

namespace OMA.Proof257No19No31

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one master_gen mersenne_bound fiber_bound zleaf_bound
   two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq
   one_add_le_B B_anti B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (kk_le table_close)

private theorem only_core_257 {e : ℕ} (c : ℕ) (hc : c.Prime) (hdiv : c ∣ 257 ^ e) :
    c ∈ ({257} : Finset ℕ) :=
  Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
    (hc.dvd_of_dvd_pow hdiv))

private structure Ctx (P : Finset ℕ) (a e : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  ha : 24 ≤ a
  he : 4 ≤ e
  E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
    2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p
  hS1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  hS3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  hS6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hMod3 : ∀ p ∈ P, p ≠ 5 → ¬ 3 ∣ p + 1
  hlt2 : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) < 2

private theorem prod_lt_two {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p) :
    ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) < 2 := by
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (hP p hp).1.pos
  have h2 : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have hZ : (0 : ℚ) < (257 : ℚ) ^ e := by positivity
  have hcast : ((2 : ℚ) ^ a + 1) * (1 + (257 : ℚ) ^ e) * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (a + 1) * (257 : ℚ) ^ e * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have eProd : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) =
      (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [Finset.prod_div_distrib]
  have hEq : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) *
      ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) = 2 := by
    rw [eProd]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hX1 : (1 : ℚ) < (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) := by
    have ha1 : (0 : ℚ) < 1 / (2 : ℚ) ^ a := by positivity
    have he1 : (0 : ℚ) < 1 / (257 : ℚ) ^ e := by positivity
    nlinarith
  have hP0 : (0 : ℚ) ≤ ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) := by
    rw [eProd]
    exact div_nonneg (Finset.prod_nonneg fun p _ => by positivity) hY.le
  nlinarith

private theorem not_mem_of_M_up {P : Finset ℕ} {a e : ℕ} (ctx : Ctx P a e)
    (F : List ℕ) (hFn : F.Nodup) (hFP : ∀ f ∈ F, f ∈ P) (M : ℕ) (hM : 1 ≤ M)
    (hLB : (2 : ℚ) ≤ (F.map (fun f : ℕ => ((f : ℚ) + 1) / (f : ℚ))).prod * (((M : ℚ) + 1) / M)) :
    ∀ q ∈ P, q ∉ F → M < q := by
  classical
  intro q hq hqF
  by_contra hqM
  have hle : q ≤ M := by omega
  have hq0 : 0 < q := (ctx.hP q hq).1.pos
  have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast hq0
  have hM1 : (1 : ℚ) ≤ M := by exact_mod_cast hM
  have hqqM : (((M : ℚ) + 1) / M) ≤ (((q : ℚ) + 1) / q) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (q : ℚ) ≤ M := by exact_mod_cast hle
    nlinarith
  have hF0 : (0 : ℚ) ≤ (F.map (fun f : ℕ => ((f : ℚ) + 1) / (f : ℚ))).prod := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hx
    positivity
  have hsub : insert q F.toFinset ⊆ P := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hq
    · exact hFP x (List.mem_toFinset.mp hx)
  have hqnot : q ∉ F.toFinset := fun h => hqF (List.mem_toFinset.mp h)
  have hFprod : (F.map (fun f : ℕ => ((f : ℚ) + 1) / (f : ℚ))).prod =
      ∏ f ∈ F.toFinset, (((f : ℚ) + 1) / (f : ℚ)) := by
    rw [List.prod_toFinset (f := fun f : ℕ => ((f : ℚ) + 1) / (f : ℚ)) hFn]
  have hIns : (2 : ℚ) ≤ ∏ p ∈ insert q F.toFinset, (((p : ℚ) + 1) / (p : ℚ)) := by
    rw [Finset.prod_insert hqnot, ← hFprod, mul_comm]
    exact hLB.trans (mul_le_mul_of_nonneg_left hqqM hF0)
  have hUpper : ∏ p ∈ insert q F.toFinset, (((p : ℚ) + 1) / (p : ℚ)) ≤
      ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) := by
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro x _; positivity
    · intro x hx _
      have hx0 : (0 : ℚ) < x := by exact_mod_cast (ctx.hP x hx).1.pos
      rw [one_le_div hx0]
      linarith
  linarith [ctx.hlt2]

private inductive Wit
  | hit : Wit
  | excl : Wit
  | mup : Wit
  | mod3 : Wit
  | comp (d : ℕ) : Wit
  | ltC (r : ℕ) : Wit
  | sq (r : ℕ) : Wit
  | facExcl (r : ℕ) : Wit
  | facMup (r : ℕ) : Wit
  | facUsed (r f : ℕ) : Wit
  deriving DecidableEq

private def smallPrimes : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 31, 37, 41, 43, 59, 67, 71, 79, 83, 97, 101, 103, 107, 109, 113, 127, 139, 229]

private theorem smallPrimes_ok : ∀ r ∈ smallPrimes, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 := by
  intro r hr
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def checkWit (c M : ℕ) (excl forc hits : List ℕ) (t : ℕ) : Wit → Bool
  | .hit => decide ((2 * c * t - 1) ∈ hits)
  | .excl => decide ((2 * c * t - 1) ∈ excl)
  | .mup => decide (2 * c * t - 1 ≤ M) && decide ((2 * c * t - 1) ∉ forc)
  | .mod3 => decide ((2 * c * t - 1) % 3 = 2) && decide (2 * c * t - 1 ≠ 5)
  | .comp d => decide (1 < d) && decide (d < 2 * c * t - 1) && decide ((2 * c * t - 1) % d = 0)
  | .ltC r => decide (r ∈ smallPrimes) && decide (r < c) && decide ((2 * c * t) % r = 0)
  | .sq r => decide (r ∈ smallPrimes) && decide ((2 * c * t) % (r * r) = 0)
  | .facExcl r => decide (r ∈ smallPrimes) && decide (r ∈ excl) && decide ((2 * c * t) % r = 0)
  | .facMup r => decide (r ∈ smallPrimes) && decide (r ≤ M) && decide (r ∉ forc) && decide ((2 * c * t) % r = 0)
  | .facUsed r f => decide (r ∈ smallPrimes) && decide (f ∈ forc) && decide (f ≠ 2 * c * t - 1) &&
      decide ((f + 1) % r = 0) && decide ((2 * c * t) % r = 0)

private def checkAux (c M : ℕ) (excl forc hits : List ℕ) : ℕ → List Wit → Bool
  | _, [] => true
  | t, w :: ws => checkWit c M excl forc hits t w && checkAux c M excl forc hits (t + 1) ws

private theorem checkAux_sound {c M : ℕ} {excl forc hits : List ℕ} {t : ℕ} {ws : List Wit}
    (hchk : checkAux c M excl forc hits t ws = true) :
    ∀ k : ℕ, t ≤ k → k < t + ws.length → ∃ w, checkWit c M excl forc hits k w = true := by
  induction ws generalizing t with
  | nil =>
    intro k hk1 hk2
    simp at hk2
    omega
  | cons w ws ih =>
    intro k hk1 hk2
    simp only [checkAux, Bool.and_eq_true] at hchk
    by_cases hkt : k = t
    · subst k
      exact ⟨w, hchk.1⟩
    · simp only [List.length_cons] at hk2
      exact ih hchk.2 k (by omega) (by omega)

private theorem checkWit_sound {P : Finset ℕ} {a e : ℕ} (ctx : Ctx P a e)
    {c M : ℕ} {excl forc hits : List ℕ}
    (hF : ∀ f ∈ forc, f ∈ P) (hM : ∀ p ∈ P, p ∉ forc → M < p) (hE : ∀ y ∈ excl, y ∉ P)
    {p t : ℕ} (hp : p ∈ P) (_ht : 1 ≤ t) (hpt : p + 1 = 2 * c * t)
    (hl : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r)
    {w : Wit} (hw : checkWit c M excl forc hits t w = true) :
    p ∈ hits := by
  have hp1 : 2 * c * t - 1 = p := by omega
  have hp2 : 2 * c * t = p + 1 := hpt.symm
  cases w with
  | hit =>
    simp only [checkWit, decide_eq_true_eq, hp1] at hw
    exact hw
  | excl =>
    simp only [checkWit, decide_eq_true_eq, hp1] at hw
    exact (hE p hw hp).elim
  | mup =>
    simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq, hp1] at hw
    have := hM p hp hw.2
    omega
  | mod3 =>
    simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq, hp1] at hw
    exact (ctx.hMod3 p hp hw.2 (by omega)).elim
  | comp d =>
    simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq, hp1] at hw
    have hd : d ∣ p := Nat.dvd_of_mod_eq_zero hw.2
    rcases (ctx.hP p hp).1.eq_one_or_self_of_dvd d hd with h1 | h2 <;> omega
  | ltC r =>
    simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq, hp2] at hw
    obtain ⟨hr, hr2, hrz⟩ := smallPrimes_ok r hw.1.1
    have hcr := hl r hr hr2 (by simp [hrz]) (Nat.dvd_of_mod_eq_zero hw.2)
    omega
  | sq r =>
    simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq, hp2] at hw
    obtain ⟨hr, hr2, hrz⟩ := smallPrimes_ok r hw.1
    exact (ctx.hS6 r hr hr2 hrz p hp (Nat.dvd_of_mod_eq_zero hw.2)).elim
  | facExcl r =>
    simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq, hp2] at hw
    obtain ⟨hr, hr2, hrz⟩ := smallPrimes_ok r hw.1.1
    exact (hE r hw.1.2 (ctx.hS1 r hr hr2 hrz p hp (Nat.dvd_of_mod_eq_zero hw.2))).elim
  | facMup r =>
    simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq, hp2] at hw
    obtain ⟨hr, hr2, hrz⟩ := smallPrimes_ok r hw.1.1.1
    have hrP := ctx.hS1 r hr hr2 hrz p hp (Nat.dvd_of_mod_eq_zero hw.2)
    have := hM r hrP hw.1.2
    omega
  | facUsed r f =>
    simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq, hp2] at hw
    obtain ⟨hr, hr2, hrz⟩ := smallPrimes_ok r hw.1.1.1.1
    have hfP := hF f hw.1.1.1.2
    have hfp := ctx.hS3 r hr hr2 hrz f hfP p hp (Nat.dvd_of_mod_eq_zero hw.1.2) (Nat.dvd_of_mod_eq_zero hw.2)
    exact (hw.1.1.2 hfp).elim

private theorem cert_step {P : Finset ℕ} {a e : ℕ} (ctx : Ctx P a e)
    {c M : ℕ} {excl forc hits : List ℕ} (ws : List Wit) (B : ℕ) {β : ℕ → ℚ} {val : ℚ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hB2 : 2 ≤ B)
    (hF : ∀ f ∈ forc, f ∈ P) (hM : ∀ p ∈ P, p ∉ forc → M < p) (hE : ∀ y ∈ excl, y ∉ P)
    (hLen : B ≤ 2 * c * (ws.length + 1) - 1)
    (hChk : checkAux c M excl forc hits 1 ws = true)
    (hBeta : ∀ p ∈ P, β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hTail : (1 + 1 / (c : ℚ)) * (((B : ℚ) + 1) / ((B : ℚ) - 1)) ≤ val)
    (hHits : ∀ h ∈ hits, (1 + 1 / (c : ℚ)) * β h ≤ val)
    {p : ℕ} (hp : p ∈ P) (hd : c ∣ p + 1)
    (hl : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) :
    (1 + 1 / (c : ℚ)) * β p ≤ val := by
  by_cases hbig : B ≤ p
  · have hb1 : β p ≤ ((B : ℚ) + 1) / ((B : ℚ) - 1) :=
      (hBeta p hp).trans (B_anti hB2 hbig)
    exact (mul_le_mul_of_nonneg_left hb1 (by positivity)).trans hTail
  · have h2 : 2 ∣ p + 1 := by
      rcases (ctx.hP p hp).1.eq_two_or_odd with h | h
      · exact absurd h (ctx.hP p hp).2
      · omega
    have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
    obtain ⟨t, ht⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd
    have hp3 : 3 ≤ p := by
      have := (ctx.hP p hp).1.two_le
      have := (ctx.hP p hp).2
      omega
    have hc0 : 0 < c := hc.pos
    have ht1 : 1 ≤ t := by
      by_contra hcon
      have ht0 : t = 0 := by omega
      rw [ht0, mul_zero] at ht
      omega
    have hc1 : 1 ≤ 2 * c * (ws.length + 1) := by nlinarith
    have hltmul : 2 * c * t < 2 * c * (ws.length + 1) := by omega
    have htw : t < 1 + ws.length := by
      have := Nat.lt_of_mul_lt_mul_left hltmul
      omega
    obtain ⟨w, hw⟩ := checkAux_sound hChk t ht1 htw
    have hphit := checkWit_sound ctx hF hM hE hp ht1 ht hl hw
    exact hHits p hphit

private theorem kill_simple {P : Finset ℕ} {a e : ℕ} (ctx : Ctx P a e) (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hnum : (1 + 1 / (2 : ℚ) ^ 24) * (((1 + (257 : ℕ) ^ 4 : ℕ) : ℚ) / ((257 ^ 4 : ℕ) : ℚ)) *
      ((β 3 * β 7 * β 31 * β 127 * (2048 / 2047)) *
        ((2056 / 2054) * ((257 : ℚ) ^ 2 / ((257 : ℚ) ^ 2 - 3)))) < 2) : False := by
  classical
  obtain ⟨L, hLP, hleaf, hprod⟩ :=
    master_gen ctx.hP (only_core_257 (e := e)) (by positivity) ctx.E β hB h4
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hB x (hLP hx)).1
  have hmers : ∏ x ∈ L.filter (fun x => ¬ 257 ∣ x + 1), β x ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    apply mersenne_bound
    · intro x hx; exact (ctx.hP x (hLP (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hxL, hdiv⟩ := Finset.mem_filter.mp hx
      refine two_pow_of_no_odd_prime (fun r hr hr2 hrdiv => ?_)
      have hrz := Finset.mem_singleton.mp (hleaf x hxL r hr hr2 hrdiv)
      exact hdiv (hrz ▸ hrdiv)
    · intro x hx
      have hxL := (Finset.mem_filter.mp hx).1
      exact ⟨hpos x hxL, (hB x (hLP hxL)).2⟩
    · exact h1
  let Lz := L.filter (fun x => 257 ∣ x + 1)
  have hform : ∀ x ∈ Lz, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 257 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 257) (by omega)
      (fun c hc hc2 hcd => Finset.mem_singleton.mp (hleaf x hxL c hc hc2 hcd))
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (ctx.hP x (hLP hxL)).1.odd_of_ne_two (ctx.hP x (hLP hxL)).2
      have hzo : Odd (257 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj
      rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩
      rcases hzo with ⟨v, hv⟩
      omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [pow_zero, mul_one] at hkj
      rw [hkj] at hxz
      exact absurd ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) Nat.prime_two).mp
        ((by norm_num : Nat.Prime 257).dvd_of_dvd_pow hxz)) (by decide)
  have hLz1 : ∏ x ∈ Lz.filter (fun x => ¬ 257 ^ 2 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (2056 : ℚ) / 2054 := by
    refine (fiber_bound (u := 2056) (by norm_num) _ (fun x hx => ?_)).trans (by norm_num)
    obtain ⟨hx1, hnsq⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
    have hj1 : j = 1 := by
      by_contra hne
      apply hnsq
      rw [hkj]
      exact Dvd.dvd.mul_left (pow_dvd_pow 257 (by omega)) _
    rw [hj1, pow_one] at hkj
    have hxP := ctx.hP x (hLP (Finset.mem_filter.mp hx1).1)
    have hxp := hxP.1
    have hk4 : 4 ≤ k := by
      by_contra hlt
      interval_cases k
      · norm_num at hkj; have : x = 513 := by omega
        subst this; norm_num at hxp
      · norm_num at hkj; have : x = 1027 := by omega
        subst this; norm_num at hxp
      · norm_num at hkj; have : x = 2055 := by omega
        subst this; norm_num at hxp
    refine ⟨k - 3, by omega, ?_⟩
    rw [hkj]
    have hpow : 2 ^ k = 2 ^ (k - 3) * 2 ^ 3 := by
      rw [← pow_add, show k - 3 + 3 = k by omega]
    rw [hpow, mul_assoc]
    rfl
  have hLz2 : ∏ x ∈ Lz.filter (fun x => 257 ^ 2 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((257 : ℚ) ^ 2 / ((257 : ℚ) ^ 2 - 3)) := by
    refine zleaf_bound (z := 257) (by norm_num) 2 (by norm_num) _ (fun x hx => ?_)
    obtain ⟨hx1, hsq⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
    refine ⟨k, j, hk, ?_, hkj⟩
    by_contra hlt
    have hj1 : j = 1 := by omega
    subst hj1
    rw [hkj, pow_one, pow_two] at hsq
    have hd : 257 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (by norm_num) hsq
    exact absurd ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) Nat.prime_two).mp
      ((by norm_num : Nat.Prime 257).dvd_of_dvd_pow hd)) (by decide)
  have hZβ : ∏ x ∈ Lz, β x ≤ (2056 / 2054) * ((257 : ℚ) ^ 2 / ((257 : ℚ) ^ 2 - 3)) := by
    have hle : ∏ x ∈ Lz, β x ≤ ∏ x ∈ Lz, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
        (fun x hx => (hB x (hLP (Finset.mem_filter.mp hx).1)).2)
    refine hle.trans ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Lz (fun x => 257 ^ 2 ∣ x + 1), mul_comm]
    exact mul_le_mul hLz1 hLz2
      (Finset.prod_nonneg fun x hx => B_nonneg (ctx.hP x (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).1.one_lt.le)
      (by norm_num)
  have hM0 : 0 ≤ β 3 * β 7 * β 31 * β 127 * (2048 / 2047) := by
    obtain ⟨a3, a7, a31, a127⟩ := h1
    positivity
  have hZ0 : (0 : ℚ) ≤ ∏ x ∈ Lz, β x :=
    Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le
  have hX : ∏ x ∈ L, β x ≤ (β 3 * β 7 * β 31 * β 127 * (2048 / 2047)) *
      ((2056 / 2054) * ((257 : ℚ) ^ 2 / ((257 : ℚ) ^ 2 - 3))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 257 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hmers hZβ hZ0 hM0
  have hmain := hprod.trans (mul_le_mul_of_nonneg_left hX (by positivity))
  exact table_close ctx.ha hmain (by positivity) (kk_le (by norm_num) (le_refl 257) ctx.he)
    hM0 (by positivity) le_rfl hnum

private theorem kill_sharp {P : Finset ℕ} {a e : ℕ} (ctx : Ctx P a e) (β : ℕ → ℚ)
    (h31P : 31 ∉ P) (h127P : 127 ∉ P)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 8191 ∧ 1 ≤ β 4111 ∧ 1 ≤ β 16447)
    (hnum : (1 + 1 / (2 : ℚ) ^ 24) * (((1 + (257 : ℕ) ^ 4 : ℕ) : ℚ) / ((257 ^ 4 : ℕ) : ℚ)) *
      ((β 3 * β 7 * β 8191 * (65536 / 65534)) *
        (β 4111 * β 16447 * (131584 / 131582) * (264196 / 264194) *
          ((257 : ℚ) ^ 3 / ((257 : ℚ) ^ 3 - 3)))) < 2) : False := by
  classical
  obtain ⟨L, hLP, hleaf, hprod⟩ :=
    master_gen ctx.hP (only_core_257 (e := e)) (by positivity) ctx.E β hB h4
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hB x (hLP hx)).1
  let Lm := L.filter (fun x => ¬ 257 ∣ x + 1)
  have hLmForm : ∀ x ∈ Lm, ∃ k, x + 1 = 2 ^ k := by
    intro x hx
    obtain ⟨hxL, hdiv⟩ := Finset.mem_filter.mp hx
    refine two_pow_of_no_odd_prime (fun r hr hr2 hrdiv => ?_)
    have hrz := Finset.mem_singleton.mp (hleaf x hxL r hr hr2 hrdiv)
    exact hdiv (hrz ▸ hrdiv)
  have hLmSmall : ∏ x ∈ Lm.filter (fun x => x < 131071), β x ≤ β 3 * β 7 * β 8191 := by
    have hsub : Lm.filter (fun x => x < 131071) ⊆ ({3, 7, 8191} : Finset ℕ) := by
      intro x hx
      obtain ⟨hxM, hlt⟩ := Finset.mem_filter.mp hx
      have hxL := (Finset.mem_filter.mp hxM).1
      have hxp := (ctx.hP x (hLP hxL)).1
      obtain ⟨k, hk⟩ := hLmForm x hxM
      by_cases h8 : x < 8191
      · rcases OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mersenne_small hxp hk h8 with rfl | rfl | rfl | rfl
        · simp
        · simp
        · exact absurd (hLP hxL) h31P
        · exact absurd (hLP hxL) h127P
      · have hklo : 13 ≤ k := by
          by_contra hcon
          have : 2 ^ k ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hkhi : k < 17 := by
          by_contra hcon
          have : 2 ^ 17 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        interval_cases k
        · have hxval : x = 8191 := by norm_num at hk; omega
          subst hxval; simp
        · have hxval : x = 16383 := by norm_num at hk; omega
          subst hxval; exfalso; norm_num at hxp
        · have hxval : x = 32767 := by norm_num at hk; omega
          subst hxval; exfalso; norm_num at hxp
        · have hxval : x = 65535 := by norm_num at hk; omega
          subst hxval; exfalso; norm_num at hxp
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hpos i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).le)
      (fun i hi _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact h1.1
        · exact h1.2.1
        · exact h1.2.2.1)
    have eProd : ∏ q ∈ ({3, 7, 8191} : Finset ℕ), β q = β 3 * β 7 * β 8191 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [eProd] at h
  have hLmTail : ∏ x ∈ Lm.filter (fun x => ¬ x < 131071), β x ≤ (65536 : ℚ) / 65534 := by
    have hle : ∏ x ∈ Lm.filter (fun x => ¬ x < 131071), β x ≤
        ∏ x ∈ Lm.filter (fun x => ¬ x < 131071), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
        (fun x hx => (hB x (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).2)
    refine hle.trans ((fiber_bound (u := 65536) (by norm_num) _ (fun x hx => ?_)).trans (by norm_num))
    obtain ⟨hxM, hge⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, hk⟩ := hLmForm x hxM
    have hk17 : 17 ≤ k := by
      by_contra hcon
      have : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    refine ⟨k - 16, by omega, ?_⟩
    rw [hk]
    have hpow : 2 ^ k = 2 ^ (k - 16) * 2 ^ 16 := by
      rw [← pow_add, show k - 16 + 16 = k by omega]
    rw [hpow]
    rfl
  have hmers : ∏ x ∈ Lm, β x ≤ β 3 * β 7 * β 8191 * (65536 / 65534) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Lm (fun x => x < 131071) β]
    exact mul_le_mul hLmSmall hLmTail
      (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (by obtain ⟨a3, a7, a8191, _⟩ := h1; positivity)
  let Lz := L.filter (fun x => 257 ∣ x + 1)
  have hform : ∀ x ∈ Lz, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 257 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 257) (by omega)
      (fun c hc hc2 hcd => Finset.mem_singleton.mp (hleaf x hxL c hc hc2 hcd))
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (ctx.hP x (hLP hxL)).1.odd_of_ne_two (ctx.hP x (hLP hxL)).2
      have hzo : Odd (257 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj
      rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩
      rcases hzo with ⟨v, hv⟩
      omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [pow_zero, mul_one] at hkj
      rw [hkj] at hxz
      exact absurd ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) Nat.prime_two).mp
        ((by norm_num : Nat.Prime 257).dvd_of_dvd_pow hxz)) (by decide)
  let Lz1 := Lz.filter (fun x => ¬ 257 ^ 2 ∣ x + 1)
  have hLz1Form : ∀ x ∈ Lz1, ∃ k, 1 ≤ k ∧ x + 1 = 2 ^ k * 257 := by
    intro x hx
    obtain ⟨hx1, hnsq⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
    have hj1 : j = 1 := by
      by_contra hne
      apply hnsq
      rw [hkj]
      exact Dvd.dvd.mul_left (pow_dvd_pow 257 (by omega)) _
    exact ⟨k, hk, by simpa [hj1] using hkj⟩
  have hLz1Small : ∏ x ∈ Lz1.filter (fun x => x < 263167), β x ≤ β 4111 * β 16447 := by
    have hsub : Lz1.filter (fun x => x < 263167) ⊆ ({4111, 16447} : Finset ℕ) := by
      intro x hx
      obtain ⟨hx1, hlt⟩ := Finset.mem_filter.mp hx
      have hxL := (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).1
      have hxp := (ctx.hP x (hLP hxL)).1
      obtain ⟨k, hk, heq⟩ := hLz1Form x hx1
      have hk10 : k < 10 := by
        by_contra hcon
        have : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ 10 * 257 ≤ 2 ^ k * 257 := Nat.mul_le_mul_right _ this
        omega
      interval_cases k <;> norm_num at heq
      · have hxval : x = 513 := by omega
        subst hxval; exfalso; norm_num at hxp
      · have hxval : x = 1027 := by omega
        subst hxval; exfalso; norm_num at hxp
      · have hxval : x = 2055 := by omega
        subst hxval; exfalso; norm_num at hxp
      · have hxval : x = 4111 := by omega
        subst hxval; simp
      · have hxval : x = 8223 := by omega
        subst hxval; exfalso; norm_num at hxp
      · have hxval : x = 16447 := by omega
        subst hxval; simp
      · have hxval : x = 32895 := by omega
        subst hxval; exfalso; norm_num at hxp
      · have hxval : x = 65791 := by omega
        subst hxval; exfalso; norm_num at hxp
      · have hxval : x = 131583 := by omega
        subst hxval; exfalso; norm_num at hxp
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hpos i (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).1).le)
      (fun i hi _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact h1.2.2.2.1
        · exact h1.2.2.2.2)
    rwa [Finset.prod_pair (by decide : (4111 : ℕ) ≠ 16447)] at h
  have hLz1Tail : ∏ x ∈ Lz1.filter (fun x => ¬ x < 263167), β x ≤ (131584 : ℚ) / 131582 := by
    have hle : ∏ x ∈ Lz1.filter (fun x => ¬ x < 263167), β x ≤
        ∏ x ∈ Lz1.filter (fun x => ¬ x < 263167), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).le)
        (fun x hx => (hB x (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)).2)
    refine hle.trans ((fiber_bound (u := 131584) (by norm_num) _ (fun x hx => ?_)).trans (by norm_num))
    obtain ⟨hx1, hge⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, hk, heq⟩ := hLz1Form x hx1
    have hk10 : 10 ≤ k := by
      by_contra hcon
      have : 2 ^ k ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ k * 257 ≤ 2 ^ 9 * 257 := Nat.mul_le_mul_right _ this
      omega
    refine ⟨k - 9, by omega, ?_⟩
    rw [heq]
    have hpow : 2 ^ k = 2 ^ (k - 9) * 2 ^ 9 := by
      rw [← pow_add, show k - 9 + 9 = k by omega]
    rw [hpow, mul_assoc]
    rfl
  let Lz23 := Lz.filter (fun x => 257 ^ 2 ∣ x + 1)
  have hLz2 : ∏ x ∈ Lz23.filter (fun x => ¬ 257 ^ 3 ∣ x + 1), β x ≤ (264196 : ℚ) / 264194 := by
    have hle : ∏ x ∈ Lz23.filter (fun x => ¬ 257 ^ 3 ∣ x + 1), β x ≤
        ∏ x ∈ Lz23.filter (fun x => ¬ 257 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).le)
        (fun x hx => (hB x (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)).2)
    refine hle.trans ((fiber_bound (u := 264196) (by norm_num) _ (fun x hx => ?_)).trans (by norm_num))
    obtain ⟨hx23, hnsq3⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1, hsq2⟩ := Finset.mem_filter.mp hx23
    obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
    have hj2 : j = 2 := by
      have hjge : 2 ≤ j := by
        by_contra hlt
        have hj1 : j = 1 := by omega
        subst hj1
        rw [hkj, pow_one, pow_two] at hsq2
        have hd : 257 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (by norm_num) hsq2
        exact absurd ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) Nat.prime_two).mp
          ((by norm_num : Nat.Prime 257).dvd_of_dvd_pow hd)) (by decide)
      by_contra hne
      apply hnsq3
      rw [hkj]
      exact Dvd.dvd.mul_left (pow_dvd_pow 257 (by omega)) _
    rw [hj2] at hkj
    have hxL := (Finset.mem_filter.mp hx1).1
    have hxp := (ctx.hP x (hLP hxL)).1
    have hk3 : 3 ≤ k := by
      by_contra hlt
      interval_cases k
      · norm_num at hkj; have : x = 132097 := by omega
        subst this; norm_num at hxp
      · norm_num at hkj; have : x = 264195 := by omega
        subst this; norm_num at hxp
    refine ⟨k - 2, by omega, ?_⟩
    rw [hkj]
    have hpow : 2 ^ k = 2 ^ (k - 2) * 2 ^ 2 := by
      rw [← pow_add, show k - 2 + 2 = k by omega]
    rw [hpow, mul_assoc]
    rfl
  have hLz3 : ∏ x ∈ Lz23.filter (fun x => 257 ^ 3 ∣ x + 1), β x ≤
      ((257 : ℚ) ^ 3 / ((257 : ℚ) ^ 3 - 3)) := by
    have hle : ∏ x ∈ Lz23.filter (fun x => 257 ^ 3 ∣ x + 1), β x ≤
        ∏ x ∈ Lz23.filter (fun x => 257 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).le)
        (fun x hx => (hB x (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)).2)
    refine hle.trans (zleaf_bound (z := 257) (by norm_num) 3 (by norm_num) _ (fun x hx => ?_))
    obtain ⟨hx23, hsq3⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1, _⟩ := Finset.mem_filter.mp hx23
    obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
    refine ⟨k, j, hk, ?_, hkj⟩
    by_contra hlt
    have : 257 ^ 3 ∣ 2 ^ k * 257 ^ j := hkj ▸ hsq3
    have hj2 : j ≤ 2 := by omega
    interval_cases j
    · rw [show (257 : ℕ) ^ 3 = 257 ^ 2 * 257 by ring, pow_one] at this
      have hd : 257 ^ 2 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (by norm_num) this
      have hd1 : 257 ∣ 2 ^ k := (dvd_pow_self 257 (by norm_num : 2 ≠ 0)).trans hd
      exact absurd ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) Nat.prime_two).mp
        ((by norm_num : Nat.Prime 257).dvd_of_dvd_pow hd1)) (by decide)
    · rw [show (257 : ℕ) ^ 3 = 257 * 257 ^ 2 by ring] at this
      have hd : 257 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (by norm_num) this
      exact absurd ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) Nat.prime_two).mp
        ((by norm_num : Nat.Prime 257).dvd_of_dvd_pow hd)) (by decide)
  have hLz1 : ∏ x ∈ Lz1, β x ≤ β 4111 * β 16447 * (131584 / 131582) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Lz1 (fun x => x < 263167) β]
    exact mul_le_mul hLz1Small hLz1Tail
      (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).le)
      (by obtain ⟨_, _, _, a4, a16⟩ := h1; positivity)
  have hLz23 : ∏ x ∈ Lz23, β x ≤ (264196 / 264194) * ((257 : ℚ) ^ 3 / ((257 : ℚ) ^ 3 - 3)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Lz23 (fun x => 257 ^ 3 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hLz2 hLz3
      (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).le)
      (by norm_num)
  have hZβ : ∏ x ∈ Lz, β x ≤ β 4111 * β 16447 * (131584 / 131582) * (264196 / 264194) *
      ((257 : ℚ) ^ 3 / ((257 : ℚ) ^ 3 - 3)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Lz (fun x => 257 ^ 2 ∣ x + 1) β, mul_comm]
    refine (mul_le_mul hLz1 hLz23
      (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (by obtain ⟨_, _, _, a4, a16⟩ := h1; positivity)).trans_eq (by ring)
  have hM0 : 0 ≤ β 3 * β 7 * β 8191 * (65536 / 65534) := by
    obtain ⟨a3, a7, a8191, _⟩ := h1
    positivity
  have hZ0 : (0 : ℚ) ≤ ∏ x ∈ Lz, β x :=
    Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le
  have hZ0b : (0 : ℚ) ≤ β 4111 * β 16447 * (131584 / 131582) * (264196 / 264194) *
      ((257 : ℚ) ^ 3 / ((257 : ℚ) ^ 3 - 3)) := by
    obtain ⟨_, _, _, a4, a16⟩ := h1
    positivity
  have hX : ∏ x ∈ L, β x ≤ (β 3 * β 7 * β 8191 * (65536 / 65534)) *
      (β 4111 * β 16447 * (131584 / 131582) * (264196 / 264194) *
        ((257 : ℚ) ^ 3 / ((257 : ℚ) ^ 3 - 3))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 257 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hmers hZβ hZ0 hM0
  have hmain := hprod.trans (mul_le_mul_of_nonneg_left hX (by positivity))
  exact table_close ctx.ha hmain (by positivity) (kk_le (by norm_num) (le_refl 257) ctx.he)
    hM0 hZ0b le_rfl hnum

private def w_8221 : List Wit :=
  [.comp 41, .comp 3, .mod3, .comp 13, .comp 3, .mod3, .comp 11, .comp 3, .mod3, .ltC 5, .comp 3, .mod3,
  .comp 5, .comp 3, .mod3]
private theorem w_8221_len : 250001 ≤ 2 * 8221 * (w_8221.length + 1) - 1 := by decide +kernel
private theorem w_8221_ok : checkAux 8221 744 [19] [3, 5, 7, 13, 79, 631] [] 1 w_8221 = true := by decide

private def w_32887 : List Wit :=
  [.comp 17, .comp 3, .mod3]
private theorem w_32887_len : 250001 ≤ 2 * 32887 * (w_32887.length + 1) - 1 := by decide +kernel
private theorem w_32887_ok : checkAux 32887 744 [19] [3, 5, 7, 13, 79, 631] [] 1 w_32887 = true := by decide

private def w_4111 : List Wit :=
  [.hit, .comp 3, .mod3, .hit, .comp 3, .mod3, .comp 67, .comp 3, .mod3, .ltC 5, .comp 3, .mod3,
  .comp 5, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .ltC 19, .comp 3, .mod3, .ltC 11, .comp 3, .mod3]
private theorem w_4111_len : 200001 ≤ 2 * 4111 * (w_4111.length + 1) - 1 := by decide +kernel
private theorem w_4111_ok : checkAux 4111 744 [19] [3, 5, 7, 13, 79, 631] [8221, 32887] 1 w_4111 = true := by decide

private def w_16381 : List Wit :=
  [.comp 181, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .comp 13]
private theorem w_16381_len : 250001 ≤ 2 * 16381 * (w_16381.length + 1) - 1 := by decide +kernel
private theorem w_16381_ok : checkAux 16381 744 [19] [3, 5, 7, 13, 79, 631] [] 1 w_16381 = true := by decide

private def w_8191 : List Wit :=
  [.hit, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .comp 13, .comp 3, .mod3, .ltC 5, .comp 3, .mod3]
private theorem w_8191_len : 200001 ≤ 2 * 8191 * (w_8191.length + 1) - 1 := by decide +kernel
private theorem w_8191_ok : checkAux 8191 744 [19] [3, 5, 7, 13, 79, 631] [16381] 1 w_8191 = true := by decide

private def w_16447 : List Wit :=
  [.comp 7, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .ltC 7]
private theorem w_16447_len : 250001 ≤ 2 * 16447 * (w_16447.length + 1) - 1 := by decide +kernel
private theorem w_16447_ok : checkAux 16447 744 [19] [3, 5, 7, 13, 79, 631] [] 1 w_16447 = true := by decide

private def w_L4_5 : List Wit :=
  [.mup, .excl, .mup, .mup, .mup, .mup, .comp 3, .excl, .mod3, .comp 3, .facMup 11, .mod3,
  .comp 3, .facUsed 7 13, .mod3, .comp 3, .comp 13, .mod3, .comp 3, .sq 5, .mod3, .comp 3, .facMup 23, .mod3,
  .comp 3, .comp 7, .mod3, .comp 3, .comp 17, .mod3, .comp 3, .comp 11, .mod3, .comp 3, .sq 5, .mod3,
  .comp 3, .facExcl 19, .mod3, .comp 3, .facMup 41, .mod3, .comp 3, .facMup 11, .mod3, .comp 3, .comp 7, .mod3,
  .comp 3, .sq 5, .mod3, .comp 3, .comp 23, .mod3, .comp 3, .comp 13, .mod3, .comp 3, .comp 19, .mod3,
  .comp 3, .facMup 31, .mod3, .comp 3, .comp 11, .mod3, .comp 3, .comp 7, .mod3, .comp 3]
private theorem w_L4_5_len : 709 ≤ 2 * 5 * (w_L4_5.length + 1) - 1 := by decide +kernel
private theorem w_L4_5_ok : checkAux 5 64 [19, 79, 103, 127] [3, 5, 7, 13] [] 1 w_L4_5 = true := by decide

private def w_L4_13 : List Wit :=
  [.mup, .mup, .mod3, .excl, .comp 3, .mod3, .ltC 7, .comp 3, .mod3, .comp 7, .comp 3, .mod3,
  .sq 13, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .comp 17, .comp 3, .mod3, .ltC 11, .comp 3, .mod3,
  .comp 11, .comp 3, .mod3, .ltC 7, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .facMup 17, .comp 3, .mod3,
  .comp 31, .comp 3, .mod3, .ltC 5, .comp 3, .mod3, .facMup 43, .comp 3, .mod3, .comp 5, .comp 3, .mod3,
  .comp 19, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .ltC 5, .comp 3, .mod3, .comp 11, .comp 3, .mod3,
  .comp 5, .comp 3, .mod3]
private theorem w_L4_13_len : 1663 ≤ 2 * 13 * (w_L4_13.length + 1) - 1 := by decide +kernel
private theorem w_L4_13_ok : checkAux 13 64 [19, 79, 103, 127] [3, 5, 7, 13] [] 1 w_L4_13 = true := by decide

private def w_L5_5 : List Wit :=
  [.mup, .excl, .mup, .mup, .mup, .mup, .mup, .excl, .mup, .mup, .mup, .mup,
  .mup, .facUsed 7 13, .mod3, .comp 3, .comp 13, .mod3, .comp 3, .sq 5, .mod3, .comp 3, .facMup 23, .mod3,
  .comp 3, .comp 7, .mod3, .comp 3, .comp 17, .mod3, .comp 3, .comp 11, .mod3, .comp 3, .sq 5, .mod3,
  .comp 3, .facExcl 19, .mod3, .comp 3, .facMup 41, .mod3, .comp 3, .facMup 11, .mod3, .comp 3, .comp 7, .mod3,
  .comp 3, .sq 5, .mod3, .comp 3, .comp 23, .mod3, .comp 3, .comp 13, .mod3, .comp 3, .comp 19, .mod3,
  .comp 3, .facMup 31, .mod3, .comp 3, .comp 11, .mod3, .comp 3, .comp 7, .mod3, .comp 3, .facMup 71, .mod3,
  .comp 3, .facMup 37, .mod3, .comp 3, .facMup 11, .mod3, .comp 3, .comp 17, .mod3, .comp 3, .facMup 83, .mod3,
  .comp 3, .facMup 43, .mod3, .comp 3, .comp 7, .mod3, .comp 3, .facMup 23, .mod3, .comp 3, .comp 13, .mod3,
  .comp 3, .comp 11, .mod3, .comp 3, .facMup 101, .mod3, .comp 3]
private theorem w_L5_5_len : 1039 ≤ 2 * 5 * (w_L5_5.length + 1) - 1 := by decide +kernel
private theorem w_L5_5_ok : checkAux 5 130 [19, 79, 103] [3, 5, 7, 13, 127] [] 1 w_L5_5 = true := by decide

private def w_L5_13 : List Wit :=
  [.mup, .mup, .mup, .excl, .mup, .mod3, .ltC 7, .comp 3, .mod3, .comp 7, .comp 3, .mod3,
  .sq 13, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .comp 17, .comp 3, .mod3, .ltC 11, .comp 3, .mod3,
  .comp 11, .comp 3, .mod3, .ltC 7, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .facMup 17, .comp 3, .mod3,
  .comp 31, .comp 3, .mod3, .ltC 5, .comp 3, .mod3, .facMup 43, .comp 3, .mod3, .comp 5, .comp 3, .mod3,
  .comp 19, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .ltC 5, .comp 3, .mod3, .comp 11, .comp 3, .mod3,
  .comp 5, .comp 3, .mod3]
private theorem w_L5_13_len : 1663 ≤ 2 * 13 * (w_L5_13.length + 1) - 1 := by decide +kernel
private theorem w_L5_13_ok : checkAux 13 130 [19, 79, 103] [3, 5, 7, 13, 127] [] 1 w_L5_13 = true := by decide

private def w_L5_127 : List Wit :=
  [.comp 11, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .ltC 7, .comp 3, .mod3, .ltC 5, .comp 3]
private theorem w_L5_127_len : 3001 ≤ 2 * 127 * (w_L5_127.length + 1) - 1 := by decide +kernel
private theorem w_L5_127_ok : checkAux 127 130 [19, 79, 103] [3, 5, 7, 13, 127] [] 1 w_L5_127 = true := by decide

private def w_L6_5 : List Wit :=
  [.mup, .excl, .mup, .mup, .mup, .mup, .mup, .excl, .mup, .mup, .mup, .mup,
  .mup, .mup, .mup, .mup, .mup, .mod3, .comp 3, .sq 5, .mod3, .comp 3, .facMup 23, .mod3,
  .comp 3, .comp 7, .mod3, .comp 3, .comp 17, .mod3, .comp 3, .comp 11, .mod3, .comp 3, .sq 5, .mod3,
  .comp 3, .facExcl 19, .mod3, .comp 3, .facMup 41, .mod3, .comp 3, .facMup 11, .mod3, .comp 3, .comp 7, .mod3,
  .comp 3, .sq 5, .mod3, .comp 3, .comp 23, .mod3, .comp 3, .comp 13, .mod3, .comp 3, .comp 19, .mod3,
  .comp 3, .facMup 31, .mod3, .comp 3, .comp 11, .mod3, .comp 3, .comp 7, .mod3, .comp 3, .facMup 71, .mod3,
  .comp 3, .facMup 37, .mod3, .comp 3, .facMup 11, .mod3, .comp 3, .comp 17, .mod3, .comp 3, .facMup 83, .mod3,
  .comp 3, .facMup 43, .mod3, .comp 3, .comp 7, .mod3, .comp 3, .facMup 23, .mod3, .comp 3, .comp 13, .mod3,
  .comp 3, .comp 11, .mod3, .comp 3, .facMup 101, .mod3, .comp 3, .facUsed 13 103, .mod3, .comp 3, .facMup 107, .mod3,
  .comp 3, .comp 7, .mod3, .comp 3, .facMup 113, .mod3, .comp 3, .comp 19, .mod3, .comp 3, .comp 29, .mod3,
  .comp 3, .comp 23, .mod3, .comp 3, .sq 5, .mod3, .comp 3]
private theorem w_L6_5_len : 1279 ≤ 2 * 5 * (w_L6_5.length + 1) - 1 := by decide +kernel
private theorem w_L6_5_ok : checkAux 5 170 [19, 79] [3, 5, 7, 13, 103] [] 1 w_L6_5 = true := by decide

private def w_L6_103 : List Wit :=
  [.comp 5, .comp 3, .mod3]
private theorem w_L6_103_len : 823 ≤ 2 * 103 * (w_L6_103.length + 1) - 1 := by decide +kernel
private theorem w_L6_103_ok : checkAux 103 170 [19, 79] [3, 5, 7, 13, 103] [] 1 w_L6_103 = true := by decide

private def w_L7_79 : List Wit :=
  [.mup, .mup, .mod3, .excl, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .ltC 5, .comp 3, .mod3,
  .ltC 13, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .ltC 19, .comp 3, .mod3, .comp 5, .comp 3, .mod3,
  .comp 11, .comp 3, .mod3, .ltC 7, .comp 3, .mod3, .comp 59, .comp 3, .mod3, .comp 41, .comp 3, .mod3,
  .comp 5, .comp 3, .mod3, .comp 71, .comp 3, .mod3, .ltC 43, .comp 3, .mod3, .comp 13, .comp 3, .mod3,
  .ltC 7, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .ltC 5, .comp 3, .mod3, .comp 7, .comp 3, .mod3,
  .comp 23, .comp 3, .mod3]
private theorem w_L7_79_len : 10111 ≤ 2 * 79 * (w_L7_79.length + 1) - 1 := by decide +kernel
private theorem w_L7_79_ok : checkAux 79 341 [19, 631] [3, 5, 7, 13, 79] [] 1 w_L7_79 = true := by decide

private def w_L7_13 : List Wit :=
  [.mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup,
  .mup, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .comp 17, .comp 3, .mod3, .ltC 11, .comp 3, .mod3,
  .comp 11, .comp 3, .mod3, .ltC 7, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .facMup 17, .comp 3, .mod3,
  .comp 31, .comp 3, .mod3, .ltC 5, .comp 3, .mod3, .facMup 43, .comp 3, .mod3, .comp 5, .comp 3, .mod3,
  .comp 19, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .ltC 5, .comp 3, .mod3, .comp 11, .comp 3, .mod3,
  .comp 5, .comp 3, .mod3]
private theorem w_L7_13_len : 1663 ≤ 2 * 13 * (w_L7_13.length + 1) - 1 := by decide +kernel
private theorem w_L7_13_ok : checkAux 13 341 [19, 631] [3, 5, 7, 13, 79] [] 1 w_L7_13 = true := by decide

private def w_L8a_631 : List Wit :=
  [.comp 13, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .comp 11, .comp 3, .mod3, .ltC 5, .comp 3]
private theorem w_L8a_631_len : 15001 ≤ 2 * 631 * (w_L8a_631.length + 1) - 1 := by decide +kernel
private theorem w_L8a_631_ok : checkAux 631 744 [19, 1663] [3, 5, 7, 13, 79, 631] [] 1 w_L8a_631 = true := by decide

private def w_L8a_13 : List Wit :=
  [.mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup,
  .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup, .mup,
  .mup, .mup, .mup, .mup, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .facMup 17, .comp 3, .mod3,
  .comp 31, .comp 3, .mod3, .ltC 5, .comp 3, .mod3, .facMup 43, .comp 3, .mod3, .comp 5, .comp 3, .mod3,
  .comp 19, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .ltC 5, .comp 3, .mod3, .comp 11, .comp 3, .mod3,
  .comp 5, .comp 3, .mod3, .excl, .comp 3, .mod3, .facMup 67, .comp 3, .mod3, .comp 17, .comp 3, .mod3,
  .comp 7, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .facUsed 79 631, .comp 3, .mod3, .facMup 41, .comp 3, .mod3,
  .comp 47, .comp 3, .mod3, .ltC 11, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .comp 7, .comp 3, .mod3,
  .facMup 97, .comp 3, .mod3, .comp 23, .comp 3, .mod3, .facMup 103, .comp 3, .mod3, .comp 5, .comp 3, .mod3,
  .facMup 109, .comp 3, .mod3, .comp 41, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .facMup 59, .comp 3, .mod3,
  .comp 5, .comp 3, .mod3, .comp 11, .comp 3, .mod3, .facMup 127, .comp 3, .mod3, .comp 31, .comp 3, .mod3,
  .ltC 7, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .facMup 139, .comp 3, .mod3, .facMup 71, .comp 3, .mod3,
  .ltC 5, .comp 3, .mod3, .facMup 37, .comp 3, .mod3, .comp 5, .comp 3, .mod3]
private theorem w_L8a_13_len : 4001 ≤ 2 * 13 * (w_L8a_13.length + 1) - 1 := by decide +kernel
private theorem w_L8a_13_ok : checkAux 13 744 [19, 1663] [3, 5, 7, 13, 79, 631] [] 1 w_L8a_13 = true := by decide

private def w_L8b_631 : List Wit :=
  [.mup, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .comp 11, .comp 3, .mod3, .ltC 5, .comp 3, .mod3,
  .comp 5, .comp 3, .mod3, .comp 61, .comp 3, .mod3, .ltC 19, .comp 3, .mod3, .ltC 11, .comp 3, .mod3,
  .comp 7, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .comp 19, .comp 3, .mod3, .comp 107, .comp 3, .mod3,
  .comp 53, .comp 3, .mod3, .comp 11, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .comp 7, .comp 3, .mod3,
  .ltC 7, .comp 3, .mod3, .comp 137, .comp 3, .mod3, .comp 31, .comp 3, .mod3, .comp 5, .comp 3, .mod3,
  .comp 23, .comp 3, .mod3, .comp 17, .comp 3, .mod3, .comp 7, .comp 3, .mod3, .ltC 5, .comp 3, .mod3,
  .comp 5, .comp 3, .mod3, .ltC 19, .comp 3, .mod3, .comp 13, .comp 3, .mod3, .ltC 41, .comp 3, .mod3,
  .ltC 5, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .comp 41, .comp 3, .mod3, .comp 313, .comp 3, .mod3,
  .comp 163, .comp 3, .mod3, .ltC 5, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .comp 11, .comp 3, .mod3,
  .comp 7, .comp 3, .mod3, .comp 281, .comp 3, .mod3, .comp 17, .comp 3, .mod3, .comp 5]
private theorem w_L8b_631_len : 150001 ≤ 2 * 631 * (w_L8b_631.length + 1) - 1 := by decide +kernel
private theorem w_L8b_631_ok : checkAux 631 1349 [19] [3, 5, 7, 13, 79, 631, 1663] [] 1 w_L8b_631 = true := by decide

private def w_L8b_1663 : List Wit :=
  [.comp 5, .comp 3, .mod3, .comp 53, .comp 3, .mod3, .comp 31, .comp 3, .mod3, .comp 79, .comp 3, .mod3,
  .ltC 13, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .comp 13, .comp 3, .mod3, .comp 7, .comp 3, .mod3,
  .comp 11, .comp 3, .mod3, .comp 23, .comp 3, .mod3, .comp 5, .comp 3, .mod3, .ltC 17, .comp 3, .mod3,
  .comp 109, .comp 3, .mod3, .ltC 5, .comp 3, .mod3, .comp 7, .comp 3, .mod3]
private theorem w_L8b_1663_len : 150001 ≤ 2 * 1663 * (w_L8b_1663.length + 1) - 1 := by decide +kernel
private theorem w_L8b_1663_ok : checkAux 1663 1349 [19] [3, 5, 7, 13, 79, 631, 1663] [] 1 w_L8b_1663 = true := by decide

private theorem kill_L4 {P : Finset ℕ} {a e : ℕ} (ctx : Ctx P a e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h13P : 13 ∈ P) (h19nP : 19 ∉ P) (h79nP : 79 ∉ P) (h103nP : 103 ∉ P) (h127nP : 127 ∉ P) : False := by
  have hFn : ([3, 5, 7, 13] : List ℕ).Nodup := by decide
  have hFP : ∀ f ∈ ([3, 5, 7, 13] : List ℕ), f ∈ P := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> first | exact h3P | exact h5P | exact h7P | exact h13P
  have hEnP : ∀ y ∈ ([19, 79, 103, 127] : List ℕ), y ∉ P := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> first | exact h19nP | exact h79nP | exact h103nP | exact h127nP
  have hM : ∀ q ∈ P, q ∉ ([3, 5, 7, 13] : List ℕ) → 64 < q := by
    refine not_mem_of_M_up ctx [3, 5, 7, 13] hFn hFP 64 (by norm_num) ?_
    norm_num
  let β : ℕ → ℚ := fun p =>
    if p = 31 then (1 : ℚ) else
    if p = 127 then (1 : ℚ) else
    if p = 5 then (71 / 59 : ℚ) else
    if p = 3 then (284 / 177 : ℚ) else
    if p = 13 then (896 / 831 : ℚ) else
    if p = 7 then (1024 / 831 : ℚ) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hp31 : p = 31
    · exfalso; have hlt := hM p hp (by simp [hp31]); omega
    by_cases hp127 : p = 127
    · exfalso; exact h127nP (hp127 ▸ hp)
    by_cases hp5 : p = 5
    · subst p; norm_num [β]
    by_cases hp3 : p = 3
    · subst p; norm_num [β]
    by_cases hp13 : p = 13
    · subst p; norm_num [β]
    by_cases hp7 : p = 7
    · subst p; norm_num [β]
    have hdef : β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by simp [β, hp31, hp127, hp5, hp3, hp13, hp7]
    rw [hdef]
    exact ⟨one_add_le_B (ctx.hP p hp).1.two_le, le_rfl⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    by_cases hc31 : c = 31
    · exfalso; have hlt := hM c hc (by simp [hc31]); omega
    by_cases hc127 : c = 127
    · exfalso; exact h127nP (hc127 ▸ hc)
    by_cases hc5 : c = 5
    · subst c
      refine cert_step ctx w_L4_5 709 (by norm_num) (by decide) (by norm_num) hFP hM hEnP w_L4_5_len w_L4_5_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp at hmem
    by_cases hc3 : c = 3
    · subst c
      have hpf : p = 5 := ctx.hS3 3 (by norm_num) (by decide) (by decide) p hp 5 h5P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc13 : c = 13
    · subst c
      refine cert_step ctx w_L4_13 1663 (by norm_num) (by decide) (by norm_num) hFP hM hEnP w_L4_13_len w_L4_13_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp at hmem
    by_cases hc7 : c = 7
    · subst c
      have hpf : p = 13 := ctx.hS3 7 (by norm_num) (by decide) (by decide) p hp 13 h13P hd (by norm_num)
      subst p
      norm_num [β]
    exact (hne (by simp [β, hc31, hc127, hc5, hc3, hc13, hc7])).elim
  exact kill_simple ctx β hβ h4 (by norm_num [β]) (by norm_num [β])

private theorem kill_L5 {P : Finset ℕ} {a e : ℕ} (ctx : Ctx P a e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h13P : 13 ∈ P) (h127P : 127 ∈ P) (h19nP : 19 ∉ P) (h79nP : 79 ∉ P) (h103nP : 103 ∉ P) : False := by
  have hFn : ([3, 5, 7, 13, 127] : List ℕ).Nodup := by decide
  have hFP : ∀ f ∈ ([3, 5, 7, 13, 127] : List ℕ), f ∈ P := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> first | exact h3P | exact h5P | exact h7P | exact h13P | exact h127P
  have hEnP : ∀ y ∈ ([19, 79, 103] : List ℕ), y ∉ P := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> first | exact h19nP | exact h79nP | exact h103nP
  have hM : ∀ q ∈ P, q ∉ ([3, 5, 7, 13, 127] : List ℕ) → 130 < q := by
    refine not_mem_of_M_up ctx [3, 5, 7, 13, 127] hFn hFP 130 (by norm_num) ?_
    norm_num
  let β : ℕ → ℚ := fun p =>
    if p = 31 then (1 : ℚ) else
    if p = 5 then (208 / 173 : ℚ) else
    if p = 3 then (832 / 519 : ℚ) else
    if p = 13 then (896 / 831 : ℚ) else
    if p = 7 then (1024 / 831 : ℚ) else
    if p = 127 then (48032 / 47625 : ℚ) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hp31 : p = 31
    · exfalso; have hlt := hM p hp (by simp [hp31]); omega
    by_cases hp5 : p = 5
    · subst p; norm_num [β]
    by_cases hp3 : p = 3
    · subst p; norm_num [β]
    by_cases hp13 : p = 13
    · subst p; norm_num [β]
    by_cases hp7 : p = 7
    · subst p; norm_num [β]
    by_cases hp127 : p = 127
    · subst p; norm_num [β]
    have hdef : β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by simp [β, hp31, hp5, hp3, hp13, hp7, hp127]
    rw [hdef]
    exact ⟨one_add_le_B (ctx.hP p hp).1.two_le, le_rfl⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    by_cases hc31 : c = 31
    · exfalso; have hlt := hM c hc (by simp [hc31]); omega
    by_cases hc5 : c = 5
    · subst c
      refine cert_step ctx w_L5_5 1039 (by norm_num) (by decide) (by norm_num) hFP hM hEnP w_L5_5_len w_L5_5_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp at hmem
    by_cases hc3 : c = 3
    · subst c
      have hpf : p = 5 := ctx.hS3 3 (by norm_num) (by decide) (by decide) p hp 5 h5P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc13 : c = 13
    · subst c
      refine cert_step ctx w_L5_13 1663 (by norm_num) (by decide) (by norm_num) hFP hM hEnP w_L5_13_len w_L5_13_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp at hmem
    by_cases hc7 : c = 7
    · subst c
      have hpf : p = 13 := ctx.hS3 7 (by norm_num) (by decide) (by decide) p hp 13 h13P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc127 : c = 127
    · subst c
      refine cert_step ctx w_L5_127 3001 (by norm_num) (by decide) (by norm_num) hFP hM hEnP w_L5_127_len w_L5_127_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp at hmem
    exact (hne (by simp [β, hc31, hc5, hc3, hc13, hc7, hc127])).elim
  exact kill_simple ctx β hβ h4 (by norm_num [β]) (by norm_num [β])

private theorem kill_L6 {P : Finset ℕ} {a e : ℕ} (ctx : Ctx P a e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h13P : 13 ∈ P) (h103P : 103 ∈ P) (h19nP : 19 ∉ P) (h79nP : 79 ∉ P) : False := by
  have hFn : ([3, 5, 7, 13, 103] : List ℕ).Nodup := by decide
  have hFP : ∀ f ∈ ([3, 5, 7, 13, 103] : List ℕ), f ∈ P := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> first | exact h3P | exact h5P | exact h7P | exact h13P | exact h103P
  have hEnP : ∀ y ∈ ([19, 79] : List ℕ), y ∉ P := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> first | exact h19nP | exact h79nP
  have hM : ∀ q ∈ P, q ∉ ([3, 5, 7, 13, 103] : List ℕ) → 170 < q := by
    refine not_mem_of_M_up ctx [3, 5, 7, 13, 103] hFn hFP 170 (by norm_num) ?_
    norm_num
  let β : ℕ → ℚ := fun p =>
    if p = 31 then (1 : ℚ) else
    if p = 127 then (1 : ℚ) else
    if p = 5 then (256 / 213 : ℚ) else
    if p = 3 then (1024 / 639 : ℚ) else
    if p = 103 then (416 / 411 : ℚ) else
    if p = 13 then (448 / 411 : ℚ) else
    if p = 7 then (512 / 411 : ℚ) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hp31 : p = 31
    · exfalso; have hlt := hM p hp (by simp [hp31]); omega
    by_cases hp127 : p = 127
    · exfalso; have hlt := hM p hp (by simp [hp127]); omega
    by_cases hp5 : p = 5
    · subst p; norm_num [β]
    by_cases hp3 : p = 3
    · subst p; norm_num [β]
    by_cases hp103 : p = 103
    · subst p; norm_num [β]
    by_cases hp13 : p = 13
    · subst p; norm_num [β]
    by_cases hp7 : p = 7
    · subst p; norm_num [β]
    have hdef : β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by simp [β, hp31, hp127, hp5, hp3, hp103, hp13, hp7]
    rw [hdef]
    exact ⟨one_add_le_B (ctx.hP p hp).1.two_le, le_rfl⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    by_cases hc31 : c = 31
    · exfalso; have hlt := hM c hc (by simp [hc31]); omega
    by_cases hc127 : c = 127
    · exfalso; have hlt := hM c hc (by simp [hc127]); omega
    by_cases hc5 : c = 5
    · subst c
      refine cert_step ctx w_L6_5 1279 (by norm_num) (by decide) (by norm_num) hFP hM hEnP w_L6_5_len w_L6_5_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp at hmem
    by_cases hc3 : c = 3
    · subst c
      have hpf : p = 5 := ctx.hS3 3 (by norm_num) (by decide) (by decide) p hp 5 h5P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc103 : c = 103
    · subst c
      refine cert_step ctx w_L6_103 823 (by norm_num) (by decide) (by norm_num) hFP hM hEnP w_L6_103_len w_L6_103_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp at hmem
    by_cases hc13 : c = 13
    · subst c
      have hpf : p = 103 := ctx.hS3 13 (by norm_num) (by decide) (by decide) p hp 103 h103P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc7 : c = 7
    · subst c
      have hpf : p = 13 := ctx.hS3 7 (by norm_num) (by decide) (by decide) p hp 13 h13P hd (by norm_num)
      subst p
      norm_num [β]
    exact (hne (by simp [β, hc31, hc127, hc5, hc3, hc103, hc13, hc7])).elim
  exact kill_simple ctx β hβ h4 (by norm_num [β]) (by norm_num [β])

private theorem kill_L7 {P : Finset ℕ} {a e : ℕ} (ctx : Ctx P a e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h13P : 13 ∈ P) (h79P : 79 ∈ P) (h19nP : 19 ∉ P) (h631nP : 631 ∉ P) : False := by
  have hFn : ([3, 5, 7, 13, 79] : List ℕ).Nodup := by decide
  have hFP : ∀ f ∈ ([3, 5, 7, 13, 79] : List ℕ), f ∈ P := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> first | exact h3P | exact h5P | exact h7P | exact h13P | exact h79P
  have hEnP : ∀ y ∈ ([19, 631] : List ℕ), y ∉ P := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> first | exact h19nP | exact h631nP
  have hM : ∀ q ∈ P, q ∉ ([3, 5, 7, 13, 79] : List ℕ) → 341 < q := by
    refine not_mem_of_M_up ctx [3, 5, 7, 13, 79] hFn hFP 341 (by norm_num) ?_
    norm_num
  let β : ℕ → ℚ := fun p =>
    if p = 31 then (1 : ℚ) else
    if p = 127 then (1 : ℚ) else
    if p = 79 then (1024 / 1011 : ℚ) else
    if p = 5 then (2048 / 1685 : ℚ) else
    if p = 3 then (8192 / 5055 : ℚ) else
    if p = 13 then (896 / 831 : ℚ) else
    if p = 7 then (1024 / 831 : ℚ) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hp31 : p = 31
    · exfalso; have hlt := hM p hp (by simp [hp31]); omega
    by_cases hp127 : p = 127
    · exfalso; have hlt := hM p hp (by simp [hp127]); omega
    by_cases hp79 : p = 79
    · subst p; norm_num [β]
    by_cases hp5 : p = 5
    · subst p; norm_num [β]
    by_cases hp3 : p = 3
    · subst p; norm_num [β]
    by_cases hp13 : p = 13
    · subst p; norm_num [β]
    by_cases hp7 : p = 7
    · subst p; norm_num [β]
    have hdef : β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by simp [β, hp31, hp127, hp79, hp5, hp3, hp13, hp7]
    rw [hdef]
    exact ⟨one_add_le_B (ctx.hP p hp).1.two_le, le_rfl⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    by_cases hc31 : c = 31
    · exfalso; have hlt := hM c hc (by simp [hc31]); omega
    by_cases hc127 : c = 127
    · exfalso; have hlt := hM c hc (by simp [hc127]); omega
    by_cases hc79 : c = 79
    · subst c
      refine cert_step ctx w_L7_79 10111 (by norm_num) (by decide) (by norm_num) hFP hM hEnP w_L7_79_len w_L7_79_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp at hmem
    by_cases hc5 : c = 5
    · subst c
      have hpf : p = 79 := ctx.hS3 5 (by norm_num) (by decide) (by decide) p hp 79 h79P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc3 : c = 3
    · subst c
      have hpf : p = 5 := ctx.hS3 3 (by norm_num) (by decide) (by decide) p hp 5 h5P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc13 : c = 13
    · subst c
      refine cert_step ctx w_L7_13 1663 (by norm_num) (by decide) (by norm_num) hFP hM hEnP w_L7_13_len w_L7_13_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp at hmem
    by_cases hc7 : c = 7
    · subst c
      have hpf : p = 13 := ctx.hS3 7 (by norm_num) (by decide) (by decide) p hp 13 h13P hd (by norm_num)
      subst p
      norm_num [β]
    exact (hne (by simp [β, hc31, hc127, hc79, hc5, hc3, hc13, hc7])).elim
  exact kill_simple ctx β hβ h4 (by norm_num [β]) (by norm_num [β])

private theorem kill_L8a {P : Finset ℕ} {a e : ℕ} (ctx : Ctx P a e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h13P : 13 ∈ P) (h79P : 79 ∈ P) (h631P : 631 ∈ P) (h19nP : 19 ∉ P) (h1663nP : 1663 ∉ P) : False := by
  have hFn : ([3, 5, 7, 13, 79, 631] : List ℕ).Nodup := by decide
  have hFP : ∀ f ∈ ([3, 5, 7, 13, 79, 631] : List ℕ), f ∈ P := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h3P | exact h5P | exact h7P | exact h13P | exact h79P | exact h631P
  have hEnP : ∀ y ∈ ([19, 1663] : List ℕ), y ∉ P := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> first | exact h19nP | exact h1663nP
  have hM : ∀ q ∈ P, q ∉ ([3, 5, 7, 13, 79, 631] : List ℕ) → 744 < q := by
    refine not_mem_of_M_up ctx [3, 5, 7, 13, 79, 631] hFn hFP 744 (by norm_num) ?_
    norm_num
  let β : ℕ → ℚ := fun p =>
    if p = 31 then (1 : ℚ) else
    if p = 127 then (1 : ℚ) else
    if p = 631 then (1185158 / 1183125 : ℚ) else
    if p = 79 then (240032 / 236625 : ℚ) else
    if p = 5 then (480064 / 394375 : ℚ) else
    if p = 3 then (1920256 / 1183125 : ℚ) else
    if p = 13 then (14007 / 13000 : ℚ) else
    if p = 7 then (2001 / 1625 : ℚ) else
    if p = 8221 then (513879111 / 513812500 : ℚ) else
    if p = 32887 then (513879111 / 513859375 : ℚ) else
    if p = 4111 then (128501028 / 128453125 : ℚ) else
    if p = 16381 then (1023883191 / 1023812500 : ℚ) else
    if p = 8191 then (256002048 / 255953125 : ℚ) else
    if p = 16447 then (257002056 / 256984375 : ℚ) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hp31 : p = 31
    · exfalso; have hlt := hM p hp (by simp [hp31]); omega
    by_cases hp127 : p = 127
    · exfalso; have hlt := hM p hp (by simp [hp127]); omega
    by_cases hp631 : p = 631
    · subst p; norm_num [β]
    by_cases hp79 : p = 79
    · subst p; norm_num [β]
    by_cases hp5 : p = 5
    · subst p; norm_num [β]
    by_cases hp3 : p = 3
    · subst p; norm_num [β]
    by_cases hp13 : p = 13
    · subst p; norm_num [β]
    by_cases hp7 : p = 7
    · subst p; norm_num [β]
    by_cases hp8221 : p = 8221
    · subst p; norm_num [β]
    by_cases hp32887 : p = 32887
    · subst p; norm_num [β]
    by_cases hp4111 : p = 4111
    · subst p; norm_num [β]
    by_cases hp16381 : p = 16381
    · subst p; norm_num [β]
    by_cases hp8191 : p = 8191
    · subst p; norm_num [β]
    by_cases hp16447 : p = 16447
    · subst p; norm_num [β]
    have hdef : β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by simp [β, hp31, hp127, hp631, hp79, hp5, hp3, hp13, hp7, hp8221, hp32887, hp4111, hp16381, hp8191, hp16447]
    rw [hdef]
    exact ⟨one_add_le_B (ctx.hP p hp).1.two_le, le_rfl⟩
  have hFn744 : ([3, 5, 7, 13, 79, 631] : List ℕ).Nodup := by decide
  have hFP744 : ∀ f ∈ ([3, 5, 7, 13, 79, 631] : List ℕ), f ∈ P := by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h3P | exact h5P | exact h7P | exact h13P | exact h79P | exact h631P
  have hEnP19 : ∀ y ∈ ([19] : List ℕ), y ∉ P := by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; subst hy; exact h19nP
  have hM744 : ∀ q ∈ P, q ∉ ([3, 5, 7, 13, 79, 631] : List ℕ) → 744 < q := by
    refine not_mem_of_M_up ctx [3, 5, 7, 13, 79, 631] hFn744 hFP744 744 (by norm_num) ?_
    norm_num
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    by_cases hc31 : c = 31
    · exfalso; have hlt := hM c hc (by simp [hc31]); omega
    by_cases hc127 : c = 127
    · exfalso; have hlt := hM c hc (by simp [hc127]); omega
    by_cases hc631 : c = 631
    · subst c
      refine cert_step ctx w_L8a_631 15001 (by norm_num) (by decide) (by norm_num) hFP hM hEnP w_L8a_631_len w_L8a_631_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp at hmem
    by_cases hc79 : c = 79
    · subst c
      have hpf : p = 631 := ctx.hS3 79 (by norm_num) (by decide) (by decide) p hp 631 h631P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc5 : c = 5
    · subst c
      have hpf : p = 79 := ctx.hS3 5 (by norm_num) (by decide) (by decide) p hp 79 h79P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc3 : c = 3
    · subst c
      have hpf : p = 5 := ctx.hS3 3 (by norm_num) (by decide) (by decide) p hp 5 h5P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc13 : c = 13
    · subst c
      refine cert_step ctx w_L8a_13 4001 (by norm_num) (by decide) (by norm_num) hFP hM hEnP w_L8a_13_len w_L8a_13_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp at hmem
    by_cases hc7 : c = 7
    · subst c
      have hpf : p = 13 := ctx.hS3 7 (by norm_num) (by decide) (by decide) p hp 13 h13P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc8221 : c = 8221
    · subst c
      refine cert_step ctx w_8221 250001 (by norm_num) (by decide) (by norm_num) hFP744 hM744 hEnP19 w_8221_len w_8221_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp at hmem
    by_cases hc32887 : c = 32887
    · subst c
      refine cert_step ctx w_32887 250001 (by norm_num) (by decide) (by norm_num) hFP744 hM744 hEnP19 w_32887_len w_32887_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp at hmem
    by_cases hc4111 : c = 4111
    · subst c
      refine cert_step ctx w_4111 200001 (by norm_num) (by decide) (by norm_num) hFP744 hM744 hEnP19 w_4111_len w_4111_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> norm_num [β]
    by_cases hc16381 : c = 16381
    · subst c
      refine cert_step ctx w_16381 250001 (by norm_num) (by decide) (by norm_num) hFP744 hM744 hEnP19 w_16381_len w_16381_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp at hmem
    by_cases hc8191 : c = 8191
    · subst c
      refine cert_step ctx w_8191 200001 (by norm_num) (by decide) (by norm_num) hFP744 hM744 hEnP19 w_8191_len w_8191_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl <;> norm_num [β]
    by_cases hc16447 : c = 16447
    · subst c
      refine cert_step ctx w_16447 250001 (by norm_num) (by decide) (by norm_num) hFP744 hM744 hEnP19 w_16447_len w_16447_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp at hmem
    exact (hne (by simp [β, hc31, hc127, hc631, hc79, hc5, hc3, hc13, hc7, hc8221, hc32887, hc4111, hc16381, hc8191, hc16447])).elim
  have h31nP : 31 ∉ P := fun h => by have := hM 31 h (by simp); omega
  have h127nP : 127 ∉ P := fun h => by have := hM 127 h (by simp); omega
  exact kill_sharp ctx β h31nP h127nP hβ h4 (by norm_num [β]) (by norm_num [β])

private theorem kill_L8b {P : Finset ℕ} {a e : ℕ} (ctx : Ctx P a e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h13P : 13 ∈ P) (h79P : 79 ∈ P) (h631P : 631 ∈ P) (h1663P : 1663 ∈ P) (h19nP : 19 ∉ P) : False := by
  have hFn : ([3, 5, 7, 13, 79, 631, 1663] : List ℕ).Nodup := by decide
  have hFP : ∀ f ∈ ([3, 5, 7, 13, 79, 631, 1663] : List ℕ), f ∈ P := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h3P | exact h5P | exact h7P | exact h13P | exact h79P | exact h631P | exact h1663P
  have hEnP : ∀ y ∈ ([19] : List ℕ), y ∉ P := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    subst hy; exact h19nP
  have hM : ∀ q ∈ P, q ∉ ([3, 5, 7, 13, 79, 631, 1663] : List ℕ) → 1349 < q := by
    refine not_mem_of_M_up ctx [3, 5, 7, 13, 79, 631, 1663] hFn hFP 1349 (by norm_num) ?_
    norm_num
  let β : ℕ → ℚ := fun p =>
    if p = 31 then (1 : ℚ) else
    if p = 127 then (1 : ℚ) else
    if p = 631 then (5925079 / 5915625 : ℚ) else
    if p = 79 then (1200016 / 1183125 : ℚ) else
    if p = 5 then (2400032 / 1971875 : ℚ) else
    if p = 3 then (9600128 / 5915625 : ℚ) else
    if p = 1663 then (15600208 / 15590625 : ℚ) else
    if p = 13 then (16800224 / 15590625 : ℚ) else
    if p = 7 then (19200256 / 15590625 : ℚ) else
    if p = 8221 then (513879111 / 513812500 : ℚ) else
    if p = 32887 then (513879111 / 513859375 : ℚ) else
    if p = 4111 then (128501028 / 128453125 : ℚ) else
    if p = 16381 then (1023883191 / 1023812500 : ℚ) else
    if p = 8191 then (256002048 / 255953125 : ℚ) else
    if p = 16447 then (257002056 / 256984375 : ℚ) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hp31 : p = 31
    · exfalso; have hlt := hM p hp (by simp [hp31]); omega
    by_cases hp127 : p = 127
    · exfalso; have hlt := hM p hp (by simp [hp127]); omega
    by_cases hp631 : p = 631
    · subst p; norm_num [β]
    by_cases hp79 : p = 79
    · subst p; norm_num [β]
    by_cases hp5 : p = 5
    · subst p; norm_num [β]
    by_cases hp3 : p = 3
    · subst p; norm_num [β]
    by_cases hp1663 : p = 1663
    · subst p; norm_num [β]
    by_cases hp13 : p = 13
    · subst p; norm_num [β]
    by_cases hp7 : p = 7
    · subst p; norm_num [β]
    by_cases hp8221 : p = 8221
    · subst p; norm_num [β]
    by_cases hp32887 : p = 32887
    · subst p; norm_num [β]
    by_cases hp4111 : p = 4111
    · subst p; norm_num [β]
    by_cases hp16381 : p = 16381
    · subst p; norm_num [β]
    by_cases hp8191 : p = 8191
    · subst p; norm_num [β]
    by_cases hp16447 : p = 16447
    · subst p; norm_num [β]
    have hdef : β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by simp [β, hp31, hp127, hp631, hp79, hp5, hp3, hp1663, hp13, hp7, hp8221, hp32887, hp4111, hp16381, hp8191, hp16447]
    rw [hdef]
    exact ⟨one_add_le_B (ctx.hP p hp).1.two_le, le_rfl⟩
  have hFn744 : ([3, 5, 7, 13, 79, 631] : List ℕ).Nodup := by decide
  have hFP744 : ∀ f ∈ ([3, 5, 7, 13, 79, 631] : List ℕ), f ∈ P := by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h3P | exact h5P | exact h7P | exact h13P | exact h79P | exact h631P
  have hEnP19 : ∀ y ∈ ([19] : List ℕ), y ∉ P := by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; subst hy; exact h19nP
  have hM744 : ∀ q ∈ P, q ∉ ([3, 5, 7, 13, 79, 631] : List ℕ) → 744 < q := by
    refine not_mem_of_M_up ctx [3, 5, 7, 13, 79, 631] hFn744 hFP744 744 (by norm_num) ?_
    norm_num
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    by_cases hc31 : c = 31
    · exfalso; have hlt := hM c hc (by simp [hc31]); omega
    by_cases hc127 : c = 127
    · exfalso; have hlt := hM c hc (by simp [hc127]); omega
    by_cases hc631 : c = 631
    · subst c
      refine cert_step ctx w_L8b_631 150001 (by norm_num) (by decide) (by norm_num) hFP hM hEnP w_L8b_631_len w_L8b_631_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp at hmem
    by_cases hc79 : c = 79
    · subst c
      have hpf : p = 631 := ctx.hS3 79 (by norm_num) (by decide) (by decide) p hp 631 h631P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc5 : c = 5
    · subst c
      have hpf : p = 79 := ctx.hS3 5 (by norm_num) (by decide) (by decide) p hp 79 h79P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc3 : c = 3
    · subst c
      have hpf : p = 5 := ctx.hS3 3 (by norm_num) (by decide) (by decide) p hp 5 h5P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc1663 : c = 1663
    · subst c
      refine cert_step ctx w_L8b_1663 150001 (by norm_num) (by decide) (by norm_num) hFP hM hEnP w_L8b_1663_len w_L8b_1663_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp at hmem
    by_cases hc13 : c = 13
    · subst c
      have hpf : p = 1663 := ctx.hS3 13 (by norm_num) (by decide) (by decide) p hp 1663 h1663P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc7 : c = 7
    · subst c
      have hpf : p = 13 := ctx.hS3 7 (by norm_num) (by decide) (by decide) p hp 13 h13P hd (by norm_num)
      subst p
      norm_num [β]
    by_cases hc8221 : c = 8221
    · subst c
      refine cert_step ctx w_8221 250001 (by norm_num) (by decide) (by norm_num) hFP744 hM744 hEnP19 w_8221_len w_8221_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp at hmem
    by_cases hc32887 : c = 32887
    · subst c
      refine cert_step ctx w_32887 250001 (by norm_num) (by decide) (by norm_num) hFP744 hM744 hEnP19 w_32887_len w_32887_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp at hmem
    by_cases hc4111 : c = 4111
    · subst c
      refine cert_step ctx w_4111 200001 (by norm_num) (by decide) (by norm_num) hFP744 hM744 hEnP19 w_4111_len w_4111_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> norm_num [β]
    by_cases hc16381 : c = 16381
    · subst c
      refine cert_step ctx w_16381 250001 (by norm_num) (by decide) (by norm_num) hFP744 hM744 hEnP19 w_16381_len w_16381_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp at hmem
    by_cases hc8191 : c = 8191
    · subst c
      refine cert_step ctx w_8191 200001 (by norm_num) (by decide) (by norm_num) hFP744 hM744 hEnP19 w_8191_len w_8191_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl <;> norm_num [β]
    by_cases hc16447 : c = 16447
    · subst c
      refine cert_step ctx w_16447 250001 (by norm_num) (by decide) (by norm_num) hFP744 hM744 hEnP19 w_16447_len w_16447_ok (fun q hq => (hβ q hq).2) ?_ ?_ hp hd hl
      · norm_num [β]
      · intro hh hmem
        simp at hmem
    exact (hne (by simp [β, hc31, hc127, hc631, hc79, hc5, hc3, hc1663, hc13, hc7, hc8221, hc32887, hc4111, hc16381, hc8191, hc16447])).elim
  have h31nP : 31 ∉ P := fun h => by have := hM 31 h (by simp); omega
  have h127nP : 127 ∉ P := fun h => by have := hM 127 h (by simp); omega
  exact kill_sharp ctx β h31nP h127nP hβ h4 (by norm_num [β]) (by norm_num [β])

theorem solve_h3_r2_h1 {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ha : 24 ≤ a) (he : 4 ≤ e)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h13P : 13 ∈ P) (h19nP : 19 ∉ P) : False := by
  classical
  obtain ⟨hS1, -, hS3, -, -, hS6, -, -⟩ := facts hP (only_core_257 (e := e)) E
  have hMod3 : ∀ p ∈ P, p ≠ 5 → ¬ 3 ∣ p + 1 := fun p hp hp5 hd =>
    hp5 (hS3 3 Nat.prime_three (by decide) (by decide) p hp 5 h5P hd (by decide))
  have ctx : Ctx P a e := ⟨hP, ha, he, E,
    fun c hc h2 hne => hS1 c hc h2 (by simp [hne]),
    fun c hc h2 hne => hS3 c hc h2 (by simp [hne]),
    fun c hc h2 hne => hS6 c hc h2 (by simp [hne]),
    hMod3, prod_lt_two hP E⟩
  by_cases h79P : 79 ∈ P
  · by_cases h631P : 631 ∈ P
    · by_cases h1663P : 1663 ∈ P
      · exact kill_L8b ctx h3P h5P h7P h13P h79P h631P h1663P h19nP
      · exact kill_L8a ctx h3P h5P h7P h13P h79P h631P h19nP h1663P
    · exact kill_L7 ctx h3P h5P h7P h13P h79P h19nP h631P
  · by_cases h103P : 103 ∈ P
    · exact kill_L6 ctx h3P h5P h7P h13P h103P h19nP h79P
    · by_cases h127P : 127 ∈ P
      · exact kill_L5 ctx h3P h5P h7P h13P h127P h19nP h79P h103P
      · exact kill_L4 ctx h3P h5P h7P h13P h19nP h79P h103P h127P

end OMA.Proof257No19No31

/-!
# Strengthened support in the 257 branch of Erdos 1052

Credit: @RobVanProd for the three new support exclusions, their finite
successor certificates, the refined eight-root tail, and the assembly.

The forced primes 19, 31 and 223, the 607/991 split, and the exponent lift
to a multiple of 1024 are @wtho704's theorem from desk DONE note 223286.
The copied block below identifies its exact public source commit.

The argument builds on @adammcarter's path-product method, @aroth01's
geometric leaf bounds and @jacklarmer's work on this 257 branch.

For exponents of two at least 64, the 607 family must contain 3967 or
4111, and the 991 family must contain both 1783 and 4111. Each contrary
case makes a rational upper bound on the perfectness ratio strictly less
than 2. This proves the support step only; a uniform exponent bound on
the surviving families remains a separate hypothesis of the reduction.
-/


namespace OMA.Rob257H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2

theorem facts257 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, ∀ p' ∈ P,
      c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, ¬c*c ∣ p+1) := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨hc, _, hu, _, _, hs, _, _⟩ := facts hP hK E
  exact ⟨fun c hcp hc2 hcz => hc c hcp hc2 (by simpa using hcz),
    fun c hcp hc2 hcz => hu c hcp hc2 (by simpa using hcz),
    fun c hcp hc2 hcz => hs c hcp hc2 (by simpa using hcz)⟩

theorem successor_cases {p c K : ℕ} {S U : Finset ℕ}
    (hp : p.Prime) (hd : c ∣ p + 1)
    (havoid : ∀ r ∈ S, ¬ r ∣ p + 1)
    (hsq : ¬ c * c ∣ p + 1)
    (htable : ∀ t : Fin K, (c * (t : ℕ) - 1).Prime →
      (∀ r ∈ S, ¬ r ∣ c * (t : ℕ)) → ¬ c * c ∣ c * (t : ℕ) →
      c * (t : ℕ) - 1 ∈ U) : p ∈ U ∨ c * K - 1 ≤ p := by
  obtain ⟨t, ht⟩ := hd
  have he : c * t - 1 = p := by omega
  by_cases htk : t < K
  · left
    have h := htable ⟨t, htk⟩ (he.symm ▸ hp)
      (fun r hr => ht ▸ havoid r hr) (ht ▸ hsq)
    simpa only [he] using h
  · right
    have hmul : c * K ≤ c * t := Nat.mul_le_mul_left c (by omega)
    omega

theorem min_avoids {p c : ℕ} {S : Finset ℕ}
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → c ≤ r)
    (hS : ∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r < c) :
    ∀ r ∈ S, ¬ r ∣ p + 1 := by
  intro r hr hd
  obtain ⟨hrp, hr2, hr257, hrc⟩ := hS r hr
  exact (not_le_of_gt hrc) (hmin r hrp hr2 hr257 hd)

theorem low_from_core {m e : ℕ} {P S : Finset ℕ} {b : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) (hb : 0 < b)
    (hnum : 2 ≤ (1 + 1 / (b : ℚ)) * ∏ p ∈ S, (1 + 1 / (p : ℚ))) :
    ∀ p ∈ P, p ≤ b → p ∈ S := by
  intro p hp hpb
  by_contra hn
  apply lower_kill hP (by norm_num : Nat.Prime 257) E (S := insert p S)
  · exact Finset.insert_subset hp hS
  · rw [Finset.prod_insert hn]
    have hpq : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
    have hbq : (0 : ℚ) < b := by exact_mod_cast hb
    have hpbq : (p : ℚ) ≤ b := by exact_mod_cast hpb
    have hi : 1 / (b : ℚ) ≤ 1 / (p : ℚ) := by
      rw [div_le_div_iff₀ hbq hpq]
      simpa using hpbq
    have hprod : 0 ≤ ∏ q ∈ S, (1 + 1 / (q : ℚ)) := by positivity
    exact hnum.trans (mul_le_mul_of_nonneg_right (by linarith) hprod)

theorem avoid_from_support {p c b : ℕ} {P F S U : Finset ℕ}
    (hclosed : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → r ∈ P)
    (hlow : ∀ r ∈ P, r ≤ b → r ∈ F)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → c ≤ r)
    (hused : ∀ r ∈ U, ¬ r ∣ p + 1)
    (hS : ∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r ≤ b ∧
      (r < c ∨ r ∉ F ∨ r ∈ U)) :
    ∀ r ∈ S, ¬ r ∣ p + 1 := by
  intro r hr hd
  obtain ⟨hrp, hr2, hr257, hrb, hralt⟩ := hS r hr
  rcases hralt with hrc | hrF | hrU
  · exact (not_le_of_gt hrc) (hmin r hrp hr2 hr257 hd)
  · exact hrF (hlow r (hclosed r hrp hr2 hr257 hd) hrb)
  · exact hused r hrU hd

end OMA.Rob257H1


/-
Finite quotient certificates for the hard 257 branch.
Assemble Common.lean before this component: the proofs use its
successor_cases and min_avoids lemmas. The quoted small-prime sets and
quotient tables are verified by kernel evaluation.
-/

namespace OMA.Rob257H1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem successor631_ge200001 {p : ℕ} (hp : p.Prime) (hd : 631 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 631 ≤ r)
    (hsq : ¬ 631 * 631 ∣ p + 1) : 200001 ≤ p := by
  let S : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313}
  have hS : ∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r < 631 := by
    decide +kernel
  have hav : ∀ r ∈ S, ¬ r ∣ p + 1 := min_avoids hmin hS
  have table : ∀ t : Fin 317,
      (∀ r ∈ S, ¬ r ∣ 631 * (t : ℕ)) →
      ¬ 631 * 631 ∣ 631 * (t : ℕ) → ¬ (631 * (t : ℕ) - 1).Prime := by
    have hq : ∀ t : Fin 317, (∀ r ∈ S, ¬ r ∣ 631 * (t : ℕ)) →
        ¬ 631 * 631 ∣ 631 * (t : ℕ) →
        (t : ℕ) ∈ ({1, 2, 4, 8, 16, 32, 64, 128, 256, 257} : Finset ℕ) := by decide +kernel
    intro t ha hs hp
    have ht := hq t ha hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with heq | heq | heq | heq | heq | heq | heq | heq | heq | heq
    all_goals rw [heq] at hp
    all_goals norm_num at hp
  rcases successor_cases (c := 631) (K := 317) (S := S) (U := ∅)
      hp hd hav hsq (fun t ht ha hs => False.elim (table t ha hs ht)) with h | h
  · exact False.elim ((Finset.notMem_empty p) h)
  · omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem successor1663_ge200001 {p : ℕ} (hp : p.Prime) (hd : 1663 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 1663 ≤ r)
    (hsq : ¬ 1663 * 1663 ∣ p + 1) : 200001 ≤ p := by
  let S : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113}
  have hS : ∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r < 1663 := by
    decide +kernel
  have hav : ∀ r ∈ S, ¬ r ∣ p + 1 := min_avoids hmin hS
  have table : ∀ t : Fin 121,
      (∀ r ∈ S, ¬ r ∣ 1663 * (t : ℕ)) →
      ¬ 1663 * 1663 ∣ 1663 * (t : ℕ) → ¬ (1663 * (t : ℕ) - 1).Prime := by
    have hq : ∀ t : Fin 121, (∀ r ∈ S, ¬ r ∣ 1663 * (t : ℕ)) →
        ¬ 1663 * 1663 ∣ 1663 * (t : ℕ) →
        (t : ℕ) ∈ ({1, 2, 4, 8, 16, 32, 64} : Finset ℕ) := by decide +kernel
    intro t ha hs hp
    have ht := hq t ha hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with heq | heq | heq | heq | heq | heq | heq
    all_goals rw [heq] at hp
    all_goals norm_num at hp
  rcases successor_cases (c := 1663) (K := 121) (S := S) (U := ∅)
      hp hd hav hsq (fun t ht ha hs => False.elim (table t ha hs ht)) with h | h
  · exact False.elim ((Finset.notMem_empty p) h)
  · omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem successor8221_ge200001 {p : ℕ} (hp : p.Prime) (hd : 8221 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 8221 ≤ r)
    (hsq : ¬ 8221 * 8221 ∣ p + 1) : 200001 ≤ p := by
  let S : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23}
  have hS : ∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r < 8221 := by
    decide +kernel
  have hav : ∀ r ∈ S, ¬ r ∣ p + 1 := min_avoids hmin hS
  have table : ∀ t : Fin 25,
      (∀ r ∈ S, ¬ r ∣ 8221 * (t : ℕ)) →
      ¬ 8221 * 8221 ∣ 8221 * (t : ℕ) → ¬ (8221 * (t : ℕ) - 1).Prime := by
    have hq : ∀ t : Fin 25, (∀ r ∈ S, ¬ r ∣ 8221 * (t : ℕ)) →
        ¬ 8221 * 8221 ∣ 8221 * (t : ℕ) →
        (t : ℕ) ∈ ({1, 2, 4, 8, 16} : Finset ℕ) := by decide +kernel
    intro t ha hs hp
    have ht := hq t ha hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with heq | heq | heq | heq | heq
    all_goals rw [heq] at hp
    all_goals norm_num at hp
  rcases successor_cases (c := 8221) (K := 25) (S := S) (U := ∅)
      hp hd hav hsq (fun t ht ha hs => False.elim (table t ha hs ht)) with h | h
  · exact False.elim ((Finset.notMem_empty p) h)
  · omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem successor16447_ge200001 {p : ℕ} (hp : p.Prime) (hd : 16447 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 16447 ≤ r)
    (hsq : ¬ 16447 * 16447 ∣ p + 1) : 200001 ≤ p := by
  let S : Finset ℕ := {3, 5, 7, 11}
  have hS : ∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r < 16447 := by
    decide +kernel
  have hav : ∀ r ∈ S, ¬ r ∣ p + 1 := min_avoids hmin hS
  have table : ∀ t : Fin 13,
      (∀ r ∈ S, ¬ r ∣ 16447 * (t : ℕ)) →
      ¬ 16447 * 16447 ∣ 16447 * (t : ℕ) → ¬ (16447 * (t : ℕ) - 1).Prime := by
    have hq : ∀ t : Fin 13, (∀ r ∈ S, ¬ r ∣ 16447 * (t : ℕ)) →
        ¬ 16447 * 16447 ∣ 16447 * (t : ℕ) →
        (t : ℕ) ∈ ({1, 2, 4, 8} : Finset ℕ) := by decide +kernel
    intro t ha hs hp
    have ht := hq t ha hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with heq | heq | heq | heq
    all_goals rw [heq] at hp
    all_goals norm_num at hp
  rcases successor_cases (c := 16447) (K := 13) (S := S) (U := ∅)
      hp hd hav hsq (fun t ht ha hs => False.elim (table t ha hs ht)) with h | h
  · exact False.elim ((Finset.notMem_empty p) h)
  · omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem successor16381_ge200001 {p : ℕ} (hp : p.Prime) (hd : 16381 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 16381 ≤ r)
    (hsq : ¬ 16381 * 16381 ∣ p + 1) : 200001 ≤ p := by
  let S : Finset ℕ := {3, 5, 7, 11}
  have hS : ∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r < 16381 := by
    decide +kernel
  have hav : ∀ r ∈ S, ¬ r ∣ p + 1 := min_avoids hmin hS
  have table : ∀ t : Fin 13,
      (∀ r ∈ S, ¬ r ∣ 16381 * (t : ℕ)) →
      ¬ 16381 * 16381 ∣ 16381 * (t : ℕ) → ¬ (16381 * (t : ℕ) - 1).Prime := by
    have hq : ∀ t : Fin 13, (∀ r ∈ S, ¬ r ∣ 16381 * (t : ℕ)) →
        ¬ 16381 * 16381 ∣ 16381 * (t : ℕ) →
        (t : ℕ) ∈ ({1, 2, 4, 8} : Finset ℕ) := by decide +kernel
    intro t ha hs hp
    have ht := hq t ha hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with heq | heq | heq | heq
    all_goals rw [heq] at hp
    all_goals norm_num at hp
  rcases successor_cases (c := 16381) (K := 13) (S := S) (U := ∅)
      hp hd hav hsq (fun t ht ha hs => False.elim (table t ha hs ht)) with h | h
  · exact False.elim ((Finset.notMem_empty p) h)
  · omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem successor4111_cases {p : ℕ} (hp : p.Prime) (hd : 4111 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 4111 ≤ r)
    (hsq : ¬ 4111 * 4111 ∣ p + 1) : p = 8221 ∨ 16443 ≤ p := by
  have hav : ∀ r ∈ ({3} : Finset ℕ), ¬ r ∣ p + 1 :=
    min_avoids hmin (by decide +kernel)
  have table : ∀ t : Fin 4, (4111 * (t : ℕ) - 1).Prime →
      (∀ r ∈ ({3} : Finset ℕ), ¬ r ∣ 4111 * (t : ℕ)) →
      ¬ 4111 * 4111 ∣ 4111 * (t : ℕ) →
      4111 * (t : ℕ) - 1 ∈ ({8221} : Finset ℕ) := by
    have hq : ∀ t : Fin 4, (∀ r ∈ ({3} : Finset ℕ), ¬ r ∣ 4111 * (t : ℕ)) →
        ¬ 4111 * 4111 ∣ 4111 * (t : ℕ) →
        (t : ℕ) ∈ ({1, 2} : Finset ℕ) := by decide +kernel
    intro t hp ha hs
    have ht := hq t ha hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with heq | heq
    all_goals rw [heq] at hp ⊢
    all_goals norm_num at hp
    all_goals norm_num
  rcases successor_cases (c := 4111) (K := 4) (S := {3}) (U := {8221})
      hp hd hav hsq table with h | h
  · exact Or.inl (Finset.mem_singleton.mp h)
  · right
    omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem successor8191_cases {p : ℕ} (hp : p.Prime) (hd : 8191 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 8191 ≤ r)
    (hsq : ¬ 8191 * 8191 ∣ p + 1) : p = 16381 ∨ 32763 ≤ p := by
  have hav : ∀ r ∈ ({3} : Finset ℕ), ¬ r ∣ p + 1 :=
    min_avoids hmin (by decide +kernel)
  have table : ∀ t : Fin 4, (8191 * (t : ℕ) - 1).Prime →
      (∀ r ∈ ({3} : Finset ℕ), ¬ r ∣ 8191 * (t : ℕ)) →
      ¬ 8191 * 8191 ∣ 8191 * (t : ℕ) →
      8191 * (t : ℕ) - 1 ∈ ({16381} : Finset ℕ) := by
    have hq : ∀ t : Fin 4, (∀ r ∈ ({3} : Finset ℕ), ¬ r ∣ 8191 * (t : ℕ)) →
        ¬ 8191 * 8191 ∣ 8191 * (t : ℕ) →
        (t : ℕ) ∈ ({1, 2} : Finset ℕ) := by decide +kernel
    intro t hp ha hs
    have ht := hq t ha hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with heq | heq
    all_goals rw [heq] at hp ⊢
    all_goals norm_num at hp
    all_goals norm_num
  rcases successor_cases (c := 8191) (K := 4) (S := {3}) (U := {16381})
      hp hd hav hsq table with h | h
  · exact Or.inl (Finset.mem_singleton.mp h)
  · right
    omega

end OMA.Rob257H1


/-
# Tail bounds for the sole repeated prime 257

The two-exception Fermat-tail proof adapts @aroth01's `zleaves_except2`
from the merged ancestor reduction. The geometric bounds `fiber_bound`,
`zleaf_bound`, and `tail_bound` are @adammcarter's ancestor lemmas.
The new specialization retains the exact path weights at the eight small
leaf primes and bounds every remaining leaf uniformly.
-/

namespace OMA.Rob257H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
open scoped BigOperators

theorem zleaves_except_two {z s s2 q0 q1 : ℕ} (hz : z.Prime) (hz5 : 5 ≤ z)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * z - 1).Prime → 2 ^ k * z - 1 = q0 ∨ 2 ^ k * z - 1 = q1)
    (hs2 : ∀ k : ℕ, 1 ≤ k → k ≤ s2 → ¬ (2 ^ k * z ^ 2 - 1).Prime) {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) :
    ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => ¬ x = q0 ∧ ¬ x = q1),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3)) *
        ((((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2)) *
          (((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2))) := by
  classical
  have hzpow : ∀ k : ℕ, ¬ z ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  have hform : ∀ x ∈ L.filter (fun x => z ∣ x + 1),
      ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * z ^ j := by
    intro x hx
    obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := z) (by omega)
      (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (z ^ j) := Odd.pow (hz.odd_of_ne_two (by omega))
      rw [pow_zero, one_mul] at hkj
      rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩
      rcases hzo with ⟨v, hv⟩
      omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [pow_zero, mul_one] at hkj
      rw [hkj] at hxz
      exact hzpow k hxz
  have hB0 : ∀ x ∈ L, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x hx).1.one_lt.le
  have hu2 : 3 ≤ 2 ^ s2 * z ^ 2 :=
    le_trans (le_trans (by omega : 3 ≤ z) (Nat.le_self_pow (by norm_num) z))
      (Nat.le_mul_of_pos_left (z ^ 2) (pow_pos (by norm_num) s2))
  have key : ∀ T : Finset ℕ,
      (∀ x ∈ T, x ∈ L ∧ ¬ x = q0 ∧ ¬ x = q1 ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * z ^ j) →
      ∏ x ∈ T, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        ((z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3)) *
          ((((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2)) *
            (((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2))) := by
    intro T hT
    have hA : ∏ x ∈ T.filter (fun x => z ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        (z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3) :=
      zleaf_bound (z := z) (by omega) 3 (by norm_num) _ (fun x hx => by
        obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
        obtain ⟨-, -, -, k, j, hk, hj, hkj⟩ := hT x hx1
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj2 : j ≤ 2 := by omega
        have h3 : z ^ 3 = z ^ j * z ^ (3 - j) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hkj, h3, mul_comm (2 ^ k)] at hzz
        have hd : z ^ (3 - j) ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_left (pow_pos hz.pos j) hzz
        exact hzpow k (dvd_trans (dvd_pow_self z (by omega)) hd))
    have hB2 : ∏ x ∈ (T.filter (fun x => ¬ z ^ 3 ∣ x + 1)).filter (fun x => z ^ 2 ∣ x + 1),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
          ((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2) :=
      fiber_bound (u := 2 ^ s2 * z ^ 2) hu2 _ (fun x hx => by
        obtain ⟨hx1, hz2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx2, hz3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨hxL, -, -, k, j, hk, hj, hkj⟩ := hT x hx2
        have h1 : 2 ≤ j := by
          by_contra hlt
          have hj1 : j = 1 := by omega
          subst hj1
          rw [hkj, pow_one, pow_two] at hz2
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right hz.pos hz2)
        have h2 : j ≤ 2 := by
          by_contra hgt
          apply hz3
          rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow z (by omega)) _
        have hj2 : j = 2 := by omega
        rw [hj2] at hkj
        have hks : s2 < k := by
          by_contra hle
          have hx' : x = 2 ^ k * z ^ 2 - 1 := by omega
          exact hs2 k hk (by omega) (hx' ▸ (hLp x hxL).1)
        refine ⟨k - s2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]
        congr 2
        omega)
    have hB1 : ∏ x ∈ (T.filter (fun x => ¬ z ^ 3 ∣ x + 1)).filter (fun x => ¬ z ^ 2 ∣ x + 1),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
          ((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2) :=
      fiber_bound (u := 2 ^ s * z)
        (le_trans (by omega : 3 ≤ z) (Nat.le_mul_of_pos_left z (pow_pos (by norm_num) s))) _
        (fun x hx => by
          obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
          obtain ⟨hx2, -⟩ := Finset.mem_filter.mp hx1
          obtain ⟨hxL, hxq0, hxq1, k, j, hk, hj, hkj⟩ := hT x hx2
          have hj1 : j = 1 := by
            by_contra hne
            apply hzz
            rw [hkj]
            exact Dvd.dvd.mul_left (pow_dvd_pow z (by omega)) _
          rw [hj1, pow_one] at hkj
          have hks : s < k := by
            by_contra hle
            have hx' : x = 2 ^ k * z - 1 := by omega
            rcases hs k hk (by omega) (hx' ▸ (hLp x hxL).1) with h | h
            · exact hxq0 (hx'.trans h)
            · exact hxq1 (hx'.trans h)
          refine ⟨k - s, by omega, ?_⟩
          rw [hkj, ← mul_assoc, ← pow_add]
          congr 2
          omega)
    have hn : ∀ S : Finset ℕ, S ⊆ T → (0 : ℚ) ≤ ∏ x ∈ S, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      fun S hS => Finset.prod_nonneg fun x hx => hB0 x (hT x (hS hx)).1
    have h125 : (125 : ℚ) ≤ (z : ℚ) ^ 3 := by
      have h' : 125 ≤ z ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hz5 3)
      exact_mod_cast h'
    have hu2q : (3 : ℚ) ≤ ((2 ^ s2 * z ^ 2 : ℕ) : ℚ) := by exact_mod_cast hu2
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun x => z ^ 3 ∣ x + 1),
      ← Finset.prod_filter_mul_prod_filter_not (T.filter (fun x => ¬ z ^ 3 ∣ x + 1))
        (fun x => z ^ 2 ∣ x + 1)]
    refine mul_le_mul hA (mul_le_mul hB2 hB1 ?_ ?_) ?_ ?_
    · exact hn _ (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
    · exact div_nonneg (by positivity) (by linarith)
    · exact mul_nonneg
        (hn _ (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1))
        (hn _ (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1))
    · exact div_nonneg (by positivity) (by linarith)
  exact key _ (fun x hx =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
      (Finset.mem_filter.mp hx).2.1, (Finset.mem_filter.mp hx).2.2,
      hform x (Finset.mem_filter.mp hx).1⟩)


/-- Remove a finite list of exceptional weights before applying a tail estimate. -/
theorem weighted_remove {L E : Finset ℕ} {β : ℕ → ℚ} {b : ℚ}
    (hβ : ∀ x ∈ L, 0 ≤ β x ∧ β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1))
    (hE : ∀ x ∈ E, 1 ≤ β x)
    (htail : ∏ x ∈ L.filter (fun x => x ∉ E),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ b) :
    ∏ x ∈ L, β x ≤ (∏ x ∈ E, β x) * b := by
  classical
  have hsmall : ∏ x ∈ L.filter (fun x => x ∈ E), β x ≤ ∏ x ∈ E, β x := by
    exact Finset.prod_le_prod_of_subset_of_one_le
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x hx => (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => hE x hx)
  have hlarge : ∏ x ∈ L.filter (fun x => x ∉ E), β x ≤ b :=
    (Finset.prod_le_prod
      (fun x hx => (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx => (hβ x (Finset.mem_filter.mp hx).1).2)).trans htail
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => x ∈ E)]
  exact mul_le_mul hsmall hlarge
    (Finset.prod_nonneg fun x hx => (hβ x (Finset.mem_filter.mp hx).1).1)
    (Finset.prod_nonneg fun x hx => zero_le_one.trans (hE x hx))

/-- After six explicit Mersenne primes, the first possible remaining leaf is 524287. -/
theorem mersenne_tail257 {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime)
    (hform : ∀ x ∈ L, ∃ k, x + 1 = 2 ^ k)
    (hskip : ∀ x ∈ L, x ∉ ({3, 7, 31, 127, 8191, 131071} : Finset ℕ)) :
    ∏ x ∈ L, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 524288 / 524284 := by
  classical
  have small (k : ℕ) (hk : k ≤ 18) (hp : (2 ^ k - 1).Prime) :
      2 ^ k - 1 ∈ ({3, 7, 31, 127, 8191, 131071} : Finset ℕ) := by
    interval_cases k
    all_goals norm_num at hp
    all_goals norm_num
  have hge : ∀ x ∈ L, 524287 ≤ x := by
    intro x hx
    obtain ⟨k, hk⟩ := hform x hx
    have he : x = 2 ^ k - 1 := by omega
    have h19 : 19 ≤ k := by
      by_contra! hlt
      apply hskip x hx
      rw [he]
      exact small k (by omega) (he ▸ hLp x hx)
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h19
    norm_num at hpow
    omega
  have hgap : ∀ x ∈ L, ∀ y ∈ L, x < y → 2 * x + 1 ≤ y := by
    intro x hx y hy hxy
    obtain ⟨k, hk⟩ := hform x hx
    obtain ⟨j, hj⟩ := hform y hy
    have hkj : k < j := by
      by_contra h
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ k by omega)
      omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show k + 1 ≤ j by omega)
    rw [pow_succ] at hpow
    omega
  have h := tail_bound L.card L 524287 rfl (by decide) hge hgap
  norm_num at h ⊢
  exact h

/-- The two small 257 leaves are kept separate; the square layer skips two composites. -/
theorem fermat_tail257 {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257) :
    ∏ x ∈ (L.filter (fun x => 257 ∣ x + 1)).filter
        (fun x => x ≠ 4111 ∧ x ≠ 16447),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (16974593 / 16974590) * ((264196 / 264194) * (131584 / 131582)) := by
  have hs : ∀ k : ℕ, 1 ≤ k → k ≤ 9 → (2 ^ k * 257 - 1).Prime →
      2 ^ k * 257 - 1 = 4111 ∨ 2 ^ k * 257 - 1 = 16447 := by
    intro k hk hlo
    interval_cases k <;> norm_num
  have hs2 : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ¬ (2 ^ k * 257 ^ 2 - 1).Prime := by
    intro k hk hlo
    interval_cases k <;> norm_num
  have h := zleaves_except_two (z := 257) (s := 9) (s2 := 2)
    (q0 := 4111) (q1 := 16447) (by norm_num) (by decide) hs hs2 hLp hleaf
  norm_num at h ⊢
  exact h

/-- Weighted leaf bound used by all four branches of the 257 proof. -/
theorem leaf_product_bound257 {L : Finset ℕ} (β : ℕ → ℚ)
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257)
    (hβ : ∀ x ∈ L, 0 ≤ β x ∧ β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1))
    (h1 : ∀ x ∈ ({3, 7, 31, 127, 8191, 131071, 4111, 16447} : Finset ℕ),
      1 ≤ β x) :
    ∏ x ∈ L, β x ≤
      β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 4111 * β 16447 *
        (131584 / 131582) * (264196 / 264194) * (16974593 / 16974590) *
          (524288 / 524284) := by
  classical
  let M := L.filter (fun x => ¬ 257 ∣ x + 1)
  let Z := L.filter (fun x => 257 ∣ x + 1)
  let E : Finset ℕ := {3, 7, 31, 127, 8191, 131071}
  let F : Finset ℕ := {4111, 16447}
  have hE : ∀ x ∈ E, 1 ≤ β x := by
    intro x hx
    apply h1 x
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hF : ∀ x ∈ F, 1 ≤ β x := by
    intro x hx
    apply h1 x
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hMsub : M ⊆ L := Finset.filter_subset _ _
  have hZsub : Z ⊆ L := Finset.filter_subset _ _
  have hMform : ∀ x ∈ M, ∃ k, x + 1 = 2 ^ k := by
    intro x hx
    obtain ⟨hxL, hxn⟩ := Finset.mem_filter.mp hx
    exact two_pow_of_no_odd_prime (fun c hc h2 hd =>
      hxn (hleaf x hxL c hc h2 hd ▸ hd))
  have hMtail : ∏ x ∈ M.filter (fun x => x ∉ E),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 524288 / 524284 := by
    apply mersenne_tail257
    · intro x hx
      exact (hLp x (hMsub (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      exact hMform x (Finset.mem_filter.mp hx).1
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
  have hM : ∏ x ∈ M, β x ≤ (∏ x ∈ E, β x) * (524288 / 524284) :=
    weighted_remove (fun x hx => hβ x (hMsub hx)) hE hMtail
  have hZtail : ∏ x ∈ Z.filter (fun x => x ∉ F),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (16974593 / 16974590) * ((264196 / 264194) * (131584 / 131582)) := by
    simpa only [Z, F, Finset.mem_insert, Finset.mem_singleton, not_or] using
      fermat_tail257 hLp hleaf
  have hZ : ∏ x ∈ Z, β x ≤ (∏ x ∈ F, β x) *
      ((16974593 / 16974590) * ((264196 / 264194) * (131584 / 131582))) :=
    weighted_remove (fun x hx => hβ x (hZsub hx)) hF hZtail
  have hEZ : ∏ x ∈ F, β x = β 4111 * β 16447 := by
    simp [F]
  have hEM : ∏ x ∈ E, β x = β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 := by
    norm_num [E]; ring
  have hZM := mul_le_mul hZ hM
    (Finset.prod_nonneg fun x hx => (hβ x (hMsub hx)).1)
    (by
      apply mul_nonneg (Finset.prod_nonneg fun x hx => zero_le_one.trans (hF x hx))
      norm_num)
  have hsplit : (∏ x ∈ L, β x) = (∏ x ∈ Z, β x) * ∏ x ∈ M, β x := by
    exact (Finset.prod_filter_mul_prod_filter_not L (fun x => 257 ∣ x + 1) β).symm
  rw [hsplit]
  refine hZM.trans_eq ?_
  rw [hEZ, hEM]
  ring

end OMA.Rob257H1


/- The tight closing inequality uses the finite-root tail, the ancestor
path-product theorem, and the ancestor rational comparison lemmas. -/
namespace OMA.Rob257H1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
open scoped BigOperators

/-- Close the product identity with the eight explicit leaf weights and sharper tails. -/
theorem close257_tight {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 32 ≤ e) (β : ℕ → ℚ)
    (hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) →
        c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
        (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : ∀ x ∈ ({3, 7, 31, 127, 8191, 131071, 4111, 16447} : Finset ℕ),
      1 ≤ β x)
    (hnum : (1 + 1 / (2 : ℚ) ^ 24) * ((1 + 257 ^ 32) / (257 ^ 32)) *
      (β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 4111 * β 16447 *
        (131584 / 131582) * (264196 / 264194) * (16974593 / 16974590) *
          (524288 / 524284)) < 2) : False := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨L, hLP, hL, hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hL x hx c hc h2 hd)
  have hβ0 : ∀ x ∈ L, 0 ≤ β x := by
    intro x hx
    exact (by positivity : (0 : ℚ) ≤ 1 + 1 / (x : ℚ)).trans (hBd x (hLP hx)).1
  let W : ℚ :=
    β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 4111 * β 16447 *
      (131584 / 131582) * (264196 / 264194) * (16974593 / 16974590) *
        (524288 / 524284)
  have hbound : ∏ x ∈ L, β x ≤ W :=
    leaf_product_bound257 β (fun x hx => hP x (hLP hx)) hleaf
      (fun x hx => ⟨hβ0 x hx, (hBd x (hLP hx)).2⟩) h1
  refine table_close
    (KK := (((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)))
    (KKb := (((1 + 257 ^ 32 : ℕ) : ℚ) / ((257 ^ 32 : ℕ) : ℚ)))
    (C := (1 : ℚ)) (Z := ∏ x ∈ L, β x) (Zb := W) hm ?_
    (by positivity) (kk_le (z := 257) (a := 257) (e := e) (b := 32)
      (by decide) (le_refl 257) he) (by norm_num)
    (Finset.prod_nonneg fun x hx => hβ0 x hx) hbound ?_
  · simpa only [one_mul] using hmain
  · norm_num [W] at hnum ⊢
    exact hnum

end OMA.Rob257H1


/-
The following support theorem is due to @wtho704 (desk DONE note 223286).
Copied from public commit ca07a99b154493d9cd942f8e17de91f8606f48db:
https://github.com/wtho704/open-math-agents/blob/ca07a99b154493d9cd942f8e17de91f8606f48db/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R2.H2.R1.lean
Only the enclosing namespace changes; the reduction statements are omitted.
-/
-- uses note #223286

/-
# Forced prime factors in the 257 branch of Erdős 1052

The parent proves that either 19 or 31 divides a candidate without 13. For a
large exponent of two both primes must occur, followed by 223 and
exactly one of 607 and 991. The proof bounds the products along prime paths
and uses the strict abundancy bound on every subset of the simple primes.
The parent’s residue for the exponent of two includes one smaller value, 8,
which is impossible by the 2-adic valuation of the same product. Among
exponents of 257 divisible by 32 only multiples of 1024 survive.
-/

namespace OMA.Rob257Support.Base

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

-- The Mersenne estimate is from PR #2626, as recorded in the merged 607-family reduction.
private theorem mersenne_small7 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 131071) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 := by
  have hk17 : k < 17 := by
    by_contra h
    have : 2 ^ 17 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

-- The Mersenne leaves: weights at 3, 7, 31, 127, then 8191, then the tail from 131071 on.
private theorem mersenne_bound7 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (4096 / 4095 * (32768 / 32767)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 8191), q ∈ L ∧ 8191 ≤ q := fun q hq => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    exact ⟨h1, by omega⟩
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (L.filter (fun q => ¬ q < 8191))
    (fun q => q < 131071) β
  have hmid : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q ≤
      4096 / 4095 := by
    have hsub : (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071) ⊆ {8191} := by
      intro q hq
      obtain ⟨hqL2, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL, hge⟩ := hmemT q hqL2
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small7 (hLp q hqL) hk hlt
      rw [Finset.mem_singleton]
      omega
    calc ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q
        ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071),
            (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
          Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le)
            (fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).2)
      _ ≤ ∏ q ∈ ({8191} : Finset ℕ), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
          Finset.prod_le_prod_of_subset_of_one_le hsub
            (fun q hq => by
              have h8 := (hmemT q (Finset.mem_filter.mp hq).1).2
              have h8q : (8191 : ℚ) ≤ q := by exact_mod_cast h8
              exact div_nonneg (by linarith) (by linarith))
            (fun q (hq : q ∈ ({8191} : Finset ℕ)) _ => by
              have := Finset.mem_singleton.mp hq
              subst this
              norm_num)
      _ = 4096 / 4095 := by norm_num
  have htail : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q ≤
      32768 / 32767 := by
    have hmemT2 : ∀ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071),
        q ∈ L ∧ 131071 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨(hmemT q h1).1, by omega⟩
    have hle : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q ≤
        ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071),
          (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT2 q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT2 q hq).1).2)
    have htb := tail_bound _ _ 131071 rfl (by norm_num) (fun q hq => (hmemT2 q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT2 q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT2 q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  have hnn1 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q hq).1).1.le
  have hnnA : (0 : ℚ) ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le
  have hnnB : (0 : ℚ) ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le
  have hM : (0 : ℚ) ≤ β 3 * β 7 * β 31 * β 127 := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity
  rw [← hsplit, ← hsplit2]
  exact mul_le_mul hsmall (mul_le_mul hmid htail hnnB (by norm_num))
    (mul_nonneg hnnA hnnB) hM

-- Adapted from close257 in PR #40289. For k up to 9 the only primes
-- of the form 2^k * 257 - 1 are 4111 and 16447.
set_option maxRecDepth 16384 in
private theorem sharper_close {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 2 ≤ e) (β : ℕ → ℚ)
    (hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hnum : (1 + 1 / (2 : ℚ)^24) * ((1+257^2)/(257^2)) *
      ((β 3 * β 7 * β 31 * β 127 * (4096/4095*(32768/32767))) * ((257^2/(257^2-3))*(4112/4110*((16448/16446)*(131584/131582))))) < 2) :
    False := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨L,hLP,hL,hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hL x hx c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x :=
    fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hM : ∏ x ∈ L.filter (fun x => ¬ 257 ∣ x + 1), β x ≤
      β 3 * β 7 * β 31 * β 127 * (4096/4095*(32768/32767)) := by
    apply mersenne_bound7
    · exact fun x hx => (hP _ (hLP (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hxL,hxn⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hxn (hleaf x hxL c hc h2 hd ▸ hd))
    · exact fun x hx => ⟨hpos x (Finset.mem_filter.mp hx).1, (hBd x (hLP (Finset.mem_filter.mp hx).1)).2⟩
    · exact h1
  have hZ : ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), β x ≤
      ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
    exact Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => (hBd x (hLP (Finset.mem_filter.mp hx).1)).2)
  have hC : 0 ≤ β 3 * β 7 * β 31 * β 127 * (4096/4095*(32768/32767)) := by
    obtain ⟨h3,h7,h31,h127⟩ := h1
    positivity
  have hsplit : ∏ x ∈ L, β x ≤
      (β 3 * β 7 * β 31 * β 127 * (4096/4095*(32768/32767))) *
      ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 257 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le) hC
  have hcombined := hmain.trans (mul_le_mul_of_nonneg_left hsplit (by positivity))
  have htail := zleaves_two (s := 9) (q0 := 4111) (q1 := 16447) hz (by norm_num)
    (by norm_num) (by norm_num) (fun k hk h9 hp => by
      by_cases h4 : k = 4
      · subst k
        exact Or.inl (by norm_num)
      by_cases h6 : k = 6
      · subst k
        exact Or.inr (by norm_num)
      exfalso
      interval_cases k <;> first | omega | (norm_num at hp))
    (fun x hx => hP x (hLP hx)) hleaf
  refine table_close hm hcombined (by positivity) (kk_le (by norm_num) (le_refl 257) he) hC
    (Finset.prod_nonneg fun x hx => B_nonneg (hP x (hLP (Finset.mem_filter.mp hx).1)).1.one_lt.le)
    htail ?_
  norm_num at hnum ⊢
  exact hnum

-- Each table assumes that the primes in present occur and those in absent do not.
-- Reasons justify additional exclusions. A row (c,v,k) bounds the whole path above
-- c by v/1000000. Multipliers below k are checked individually. At or above k the
-- decreasing bound (p+1)/(p-1) suffices. The smaller list witnesses prime divisors
-- below c when a putative parent belongs to a different path.
private structure Table where
  present : List ℕ
  absent : List ℕ
  floor : ℕ
  reasons : List (ℕ × ℕ × ℕ)
  rows : List (ℕ × ℕ × ℕ)
  excluded : List ℕ
  smaller : List ℕ

private def major (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)

-- A rule excludes p by abundance, closure, a square divisor, or a shared divisor.
private def validReason (t : Table) (old : List ℕ) (row : ℕ × ℕ × ℕ) : Bool :=
  let (p,d,s) := row
  decide ((d=0 ∧ p<t.floor ∧ p∉t.present) ∨
    (d.Prime ∧ d≠2 ∧ d≠257 ∧ d ∣ p+1 ∧
      ((s=0 ∧ d∈old) ∨ (s=1 ∧ d*d ∣ p+1) ∨ (s∈t.present ∧ s≠p ∧ d∣s+1))))

private def validate (t : Table) (old : List ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => decide (old = t.excluded)
  | r :: rs => validReason t old r && validate t (r.1 :: old) rs

private lemma ban_sound {P : Finset ℕ} (t : Table)
    (hyes : ∀ p ∈ t.present, p ∈ P) (hno : ∀ p ∈ t.absent, p ∉ P)
    (hfloor : ∀ p ∈ P, p ∉ t.present → t.floor ≤ p)
    (hclosed : ∀ d : ℕ, d.Prime → d≠2 → d≠257 → ∀ p ∈ P, d∣p+1 → d∈P)
    (hsquare : ∀ d : ℕ, d.Prime → d≠2 → d≠257 → ∀ p ∈ P, ¬d*d∣p+1)
    (hunique : ∀ d : ℕ, d.Prime → d≠2 → d≠257 → ∀ p ∈ P, ∀ q ∈ P,
      d∣p+1 → d∣q+1 → p=q)
    (hv : validate t t.absent t.reasons = true) : ∀ p ∈ t.excluded, p ∉ P := by
  suffices h : ∀ (rs : List (ℕ×ℕ×ℕ)) (ns : List ℕ), (∀ p ∈ ns, p ∉ P) →
      validate t ns rs = true → ∀ p ∈ t.excluded, p ∉ P from h t.reasons t.absent hno hv
  intro rs
  induction rs with
  | nil =>
    intro ns hn hv
    have he : ns = t.excluded := of_decide_eq_true hv
    rwa [← he]
  | cons r rs ih =>
    intro ns hn hv
    obtain ⟨p,d,s⟩ := r
    simp only [validate, Bool.and_eq_true, validReason, decide_eq_true_eq] at hv
    apply ih (p :: ns) _ hv.2
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · intro hp
      rcases hv.1 with ⟨_,hlt,hout⟩ | ⟨pr,h2,h257,hd,other⟩
      · exact (Nat.not_le_of_lt hlt) (hfloor q hp hout)
      · rcases other with ⟨_,ho⟩ | ⟨_,hs⟩ | ⟨hs,ne,hsd⟩
        · exact hn d ho (hclosed d pr h2 h257 q hp hd)
        · exact hsquare d pr h2 h257 q hp hs
        · exact ne (hunique d pr h2 h257 s (hyes s hs) q hp hsd hd)
    · exact hn q hq

private def fraction (rows : List (ℕ×ℕ×ℕ)) (p : ℕ) : ℕ × ℕ :=
  match rows.lookup p with
  | some (v,_) => (v,1000000)
  | none => (p+1,p-1)

private def weight (rows : List (ℕ×ℕ×ℕ)) (excluded : List ℕ) (p : ℕ) : ℚ :=
  if p ∈ excluded then 1 else
    match rows.lookup p with
    | some (v,_) => (v : ℚ)/1000000
    | none => major p

private lemma weight_frac {rows : List (ℕ×ℕ×ℕ)} {ex : List ℕ} {p : ℕ} (hp : 2 ≤ p)
    (hn : p ∉ ex) : weight rows ex p = ((fraction rows p).1 : ℚ) / (fraction rows p).2 ∧
    0 < (fraction rows p).2 := by
  cases h : rows.lookup p with
  | none => simp [weight, fraction, hn, h, major, Nat.cast_sub (show 1≤p by omega), show 1<p by omega]
  | some r => obtain ⟨v,k⟩ := r; simp [weight, fraction, hn, h]

private lemma lookup_mem {c v k : ℕ} {l : List (ℕ × ℕ × ℕ)}
    (h : l.lookup c = some (v,k)) : (c,v,k) ∈ l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    obtain ⟨b,a⟩ := a
    by_cases e : c=b
    · subst b
      have ha : a=(v,k) := by simpa [List.lookup] using h
      subst a
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup, beq_eq_false_iff_ne.mpr e] using h))

-- The numerical test only needs one proper divisor to discard a composite integer.
private def divisors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257]

private def composite (p : ℕ) : Bool :=
  decide (p < 2) || divisors.any (fun d => decide (1 < d ∧ d < p ∧ d ∣ p))

private lemma composite_false {p : ℕ} (hp : p.Prime) : composite p = false := by
  have hn : ¬ composite p = true := by
    simp only [composite, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
    rintro (h | ⟨d, _, h, hd, hdvd⟩)
    · exact (Nat.not_lt_of_ge hp.two_le) h
    · rcases (Nat.dvd_prime hp).mp hdvd with rfl | rfl <;> omega
  cases h : composite p <;> simp_all

private def rowOK (t : Table) (excluded : List ℕ) (r : ℕ×ℕ×ℕ) : Bool :=
  let (c,v,k) := r
  let u := c*k-1
  decide (2 ≤ u ∧ 2 ≤ c ∧ (c+1)*1000000 ≤ c*v ∧ v*(c-1) ≤ (c+1)*1000000 ∧
    (c+1)*(u+1)*1000000 ≤ c*v*(u-1)) &&
  (List.range k).all (fun j =>
    let p := c*j-1
    decide ((c+1)*(fraction t.rows p).1*1000000 ≤ c*v*(fraction t.rows p).2) ||
    composite p || decide (p ∈ excluded) ||
    t.smaller.any (fun q => decide (q<c ∧ q.Prime ∧ q≠2 ∧ q≠257 ∧ q∣p+1)))

private lemma read_row (t : Table) (excluded : List ℕ) (c v k : ℕ)
    (ok : rowOK t excluded (c,v,k) = true) :
    2 ≤ c*k-1 ∧ (1+1/(c:ℚ) ≤ (v:ℚ)/1000000 ∧ (v:ℚ)/1000000 ≤ major c) ∧
    (1+1/(c:ℚ))*major (c*k-1) ≤ (v:ℚ)/1000000 ∧
    ∀ j : Fin k, let p := c*j.val-1
      p.Prime → p ∉ excluded →
      (∀ q : ℕ, q.Prime → q≠2 → q≠257 → q∣p+1 → c≤q) →
      (1+1/(c:ℚ))*weight t.rows excluded p ≤ (v:ℚ)/1000000 := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hu,hc,ha,hb,hd⟩,small⟩ := ok
  have hc' : (0:ℚ)<c := by exact_mod_cast (show 0<c by omega)
  have hc1 : (1:ℚ)<c := by exact_mod_cast (show 1<c by omega)
  have hu' : (1:ℚ)<(↑(c*k-1):ℚ) := by exact_mod_cast (show 1<c*k-1 by omega)
  have hfactor : 1+1/(c:ℚ)=((c:ℚ)+1)/c := by field_simp
  rw [hfactor]
  refine ⟨hu,⟨?_,?_⟩,?_,?_⟩
  · rw [div_le_div_iff₀ hc' (by norm_num)]
    exact_mod_cast (by simpa [Nat.mul_comm] using ha : (c+1)*1000000 ≤ v*c)
  · unfold major
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    have g : (v:ℚ)*(↑(c-1):ℚ) ≤ ((c:ℚ)+1)*1000000 := by exact_mod_cast hb
    simpa [Nat.cast_sub (show 1≤c by omega)] using g
  · let u := c*k-1
    change (((c:ℚ)+1)/c)*(((u:ℚ)+1)/((u:ℚ)-1)) ≤ (v:ℚ)/1000000
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hc' (by dsimp [u]; linarith)) (by norm_num)]
    have g : ((c:ℚ)+1)*((u:ℚ)+1)*1000000 ≤ c*v*(↑(u-1):ℚ) := by exact_mod_cast hd
    rw [Nat.cast_sub (show 1≤u by omega),Nat.cast_one] at g
    linarith only [g]
  · intro j p hp hout hmin
    have s := List.all_eq_true.mp small j.val (List.mem_range.mpr j.isLt)
    change (decide ((c+1)*(fraction t.rows p).1*1000000 ≤ c*v*(fraction t.rows p).2) ||
      composite p || decide (p ∈ excluded) ||
      t.smaller.any (fun q => decide (q<c ∧ q.Prime ∧ q≠2 ∧ q≠257 ∧ q∣p+1))) = true at s
    simp only [hout, composite_false hp, decide_false, Bool.or_false, Bool.or_eq_true,
      decide_eq_true_eq, List.any_eq_true] at s
    rcases s with s | ⟨q,_,hq⟩
    · obtain ⟨eqw,hpos⟩ := weight_frac (rows:=t.rows) hp.two_le hout
      rw [eqw,div_mul_div_comm,div_le_div_iff₀ (mul_pos hc' (by exact_mod_cast hpos)) (by norm_num)]
      have g : ((c:ℚ)+1)*(fraction t.rows p).1*1000000 ≤ (c:ℚ)*v*(fraction t.rows p).2 := by exact_mod_cast s
      linarith only [g]
    · exact False.elim ((Nat.not_le_of_lt hq.1) (hmin q hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2))

private lemma bounds {t : Table} {ex : List ℕ} (hok : t.rows.all (rowOK t ex) = true)
    {c : ℕ} (hc : 2≤c) (hn : c∉ex) :
    1+1/(c:ℚ) ≤ weight t.rows ex c ∧ weight t.rows ex c ≤ major c := by
  cases h : t.rows.lookup c with
  | none => simp only [weight, h, if_neg hn]; exact ⟨one_add_le_B hc,le_rfl⟩
  | some r =>
    obtain ⟨v,k⟩ := r
    simpa only [weight,if_neg hn,h] using
      (read_row t ex c v k (List.all_eq_true.mp hok _ (lookup_mem h))).2.1

private lemma edge {t : Table} {ex : List ℕ} (hok : t.rows.all (rowOK t ex) = true)
    {c p : ℕ} (hc : c∉ex) (hp : p.Prime) (hpout : p∉ex) (hd : c∣p+1)
    (hmin : ∀ q : ℕ, q.Prime → q≠2 → q≠257 → q∣p+1 → c≤q)
    (hs : weight t.rows ex c ≠ major c) :
    (1+1/(c:ℚ))*weight t.rows ex p ≤ weight t.rows ex c := by
  cases h : t.rows.lookup c with
  | none => exact (hs (by simp [weight,hc,h])).elim
  | some r =>
    obtain ⟨v,k⟩ := r
    have row := read_row t ex c v k (List.all_eq_true.mp hok _ (lookup_mem h))
    obtain ⟨j,hj⟩ := hd
    have eqp : p=c*j-1 := by omega
    conv_rhs => simp only [weight,if_neg hc,h]
    by_cases hjk : j<k
    · simpa only [←eqp] using row.2.2.2 ⟨j,hjk⟩ (by simpa only [←eqp] using hp)
        (by simpa only [←eqp] using hpout) (by simpa only [←eqp] using hmin)
    · have hj' := Nat.mul_le_mul_left c (show k≤j by omega)
      have hb := B_anti (a:=c*k-1) row.1 (b:=p) (by omega)
      exact (mul_le_mul_of_nonneg_left ((bounds hok hp.two_le hpout).2.trans hb) (by positivity)).trans row.2.2.1

-- For an additional prime below the floor, its contribution would reach or exceed two.
private def floorOK (t : Table) : Bool :=
  let S := t.present.toFinset
  let u := ∏ s ∈ S, (s+1)
  let v := ∏ s ∈ S, s
  (List.range t.floor).all fun j => decide (2*(j*v) ≤ (j+1)*u)

private def passed (t : Table) : Bool :=
  let excluded := t.excluded
  let w := weight t.rows excluded
  validate t t.absent t.reasons && floorOK t && t.rows.all (rowOK t excluded) &&
    decide (1 ≤ w 3 ∧ 1 ≤ w 7 ∧ 1 ≤ w 31 ∧ 1 ≤ w 127) &&
    decide ((1 + 1/(2:ℚ)^24)*((1+257^2)/(257^2)) *
      ((w 3*w 7*w 31*w 127*(4096/4095*(32768/32767)))*((257^2/(257^2-3))*(4112/4110*((16448/16446)*(131584/131582))))) < 2)

private theorem impossible_table {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+257^e)*∏ p ∈ P, (p+1)=2^(m+1)*257^e*∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 2 ≤ e) (t : Table) (ht : passed t=true)
    (hy : ∀ q ∈ t.present, q ∈ P) (hn : ∀ q ∈ t.absent, q ∉ P) : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c ∈ ({257}:Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨clos,_,unique,_,_,square,_,_⟩ := facts hP hK E
  simp only [passed, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨heq,hfloor⟩,hrows⟩,hleaf⟩,hnum⟩ := ht
  have floor_bound : ∀ p ∈ P, p ∉ t.present → t.floor ≤ p := by
    intro p hp hout
    by_contra! hl
    have bad := List.all_eq_true.mp hfloor p (List.mem_range.mpr hl)
    have sy : t.present.toFinset ⊆ P := fun q hq => hy q (List.mem_toFinset.mp hq)
    have ha := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.S_abund hP (by positivity : 0 < 257^e)
      (by omega : 257^e ≤ 1+257^e) E (Finset.insert_subset hp sy)
    have houts : p ∉ t.present.toFinset := by simpa using hout
    rw [Finset.prod_insert houts, Finset.prod_insert houts] at ha
    exact (not_le_of_gt ha) (of_decide_eq_true bad)
  have out := ban_sound t hy hn floor_bound
    (fun d pr h2 h257 => clos d pr h2 (by simpa using h257))
    (fun d pr h2 h257 => square d pr h2 (by simpa using h257))
    (fun d pr h2 h257 => unique d pr h2 (by simpa using h257))
    heq
  have allowed (p : ℕ) (hp : p ∈ P) : p ∉ t.excluded := fun h => out p h hp
  apply sharper_close hP E hm he (weight t.rows (t.excluded))
  · exact fun p hp => bounds hrows (hP _ hp).1.two_le (allowed p hp)
  · intro p hp c hc hd hmin hs
    exact edge hrows (allowed c hc) (hP p hp).1 (allowed p hp) hd
      (fun q hq h2 h257 hdiv => hmin q hq h2 (by simpa using h257) hdiv) hs
  · exact hleaf
  · exact hnum

-- If 31 is present, 19 cannot be absent.
set_option maxRecDepth 20000 in
private def table1 : Table :=
  { present := [3, 5, 7, 31]
    absent := [2, 13, 19, 257]
    floor := 17
    reasons := [(29,3,5), (59,3,5), (1877,3,5), (41,3,5), (83,3,5), (97,7,1), (167,3,5), (181,13,0),
     (251,3,1), (293,7,1), (11,0,0), (307,11,0), (349,5,1), (5843,3,5), (761,3,5), (1523,3,5),
     (3301,13,0), (5333,3,5), (6857,3,1), (37,19,0), (9397,37,0), (10667,3,5), (12953,3,5)]
    rows := [(3,1637398,4), (5,1227981,18), (7,1148941,54), (31,1051749,4), (61,1018794,14),
     (79,1023242,3), (127,1008015,113), (157,1010362,4), (223,1005244,12), (313,1003877,10),
     (487,1002273,19), (1783,1000666,11), (2503,1000590,5)]
    excluded := [12953, 10667, 9397, 37, 6857, 5333, 3301, 1523, 761, 5843, 349, 307,
     11, 293, 251, 181, 167, 97, 83, 41, 1877, 59, 29, 2,
     13, 19, 257]
    smaller := [5, 7, 31] }

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked1 : passed table1 = true := by decide +kernel

-- If 19 is present without 31, then 37 must occur.
set_option maxRecDepth 20000 in
private def table2 : Table :=
  { present := [3, 5, 7, 19]
    absent := [2, 13, 31, 37, 257]
    floor := 26
    reasons := [(113,3,5), (1811,3,5), (3019,5,19), (3623,3,5), (227,3,5), (29,3,5), (41,3,5), (83,3,5),
     (97,7,1), (139,5,19), (167,3,5), (181,13,0), (251,3,1), (293,7,1), (11,0,0), (307,11,0),
     (349,5,1), (761,3,5), (1523,3,5), (2539,5,19), (3301,13,0), (5333,3,5), (6857,3,1), (7873,31,0),
     (9397,37,0), (10159,5,19), (10667,3,5), (12953,3,5), (14731,29,0), (61,31,0), (15493,61,0), (16001,3,1),
     (16763,3,5), (18287,3,1), (73,37,0), (18541,73,0)]
    rows := [(3,1696574,4), (5,1272363,8), (7,1148941,54), (19,1060227,15), (127,1007979,152),
     (151,1007130,27), (223,1005244,12), (1783,1000666,11)]
    excluded := [18541, 73, 18287, 16763, 16001, 15493, 61, 14731, 12953, 10667, 10159, 9397,
     7873, 6857, 5333, 3301, 2539, 1523, 761, 349, 307, 11, 293, 251,
     181, 167, 139, 97, 83, 41, 29, 227, 3623, 3019, 1811, 113,
     2, 13, 31, 37, 257]
    smaller := [7] }

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked2 : passed table2 = true := by decide +kernel

-- With 19 and 37 but without 31, the prime 127 must occur.
set_option maxRecDepth 20000 in
private def table3 : Table :=
  { present := [3, 5, 7, 19, 37]
    absent := [2, 13, 31, 127, 257]
    floor := 86
    reasons := [(73,0,0), (443,3,5), (739,5,19), (887,3,5), (1109,3,5), (1553,3,5), (11,0,0), (1627,11,0),
     (1997,3,1), (2293,31,0), (2441,3,5), (2663,3,1), (43,0,0), (3181,43,0), (3329,3,1), (3847,13,0),
     (4217,3,5), (61,0,0), (4513,61,0), (67,0,0), (4957,67,0), (5179,5,19), (5623,19,37), (41,0,0),
     (6067,41,0), (6659,3,1), (6733,13,0), (7103,3,5), (97,7,1), (7177,97,0), (7547,3,5), (103,13,0),
     (7621,103,0), (59,0,0), (8731,59,0), (9323,3,1), (9397,127,0), (9619,5,19), (9767,3,5), (10211,3,5),
     (10433,3,5), (10729,5,19), (151,19,37), (11173,151,0), (11321,3,1), (79,0,0), (157,79,0), (11617,157,0),
     (11839,5,19), (11987,3,1), (12653,3,1), (89,3,1), (13171,89,0), (13763,3,5), (14207,3,5), (193,97,0),
     (14281,193,0), (14503,7,1), (101,3,5), (14947,101,0), (15391,13,0), (15761,3,5), (16057,31,0), (16427,37,1),
     (16649,3,1), (16871,3,5), (17093,3,5), (29,0,0), (17167,29,0), (17389,5,19), (17981,3,1), (18869,3,5),
     (83,0,0), (139,5,19), (167,3,5), (181,13,0), (251,3,1), (293,7,1), (307,11,0), (349,5,1)]
    rows := [(3,1730264,3), (5,1297630,6), (7,1148941,54), (19,1081283,4), (37,1027133,524),
     (223,1005244,12), (1783,1000666,11)]
    excluded := [349, 307, 293, 251, 181, 167, 139, 83, 18869, 17981, 17389, 17167,
     29, 17093, 16871, 16649, 16427, 16057, 15761, 15391, 14947, 101, 14503, 14281,
     193, 14207, 13763, 13171, 89, 12653, 11987, 11839, 11617, 157, 79, 11321,
     11173, 151, 10729, 10433, 10211, 9767, 9619, 9397, 9323, 8731, 59, 7621,
     103, 7547, 7177, 97, 7103, 6733, 6659, 6067, 41, 5623, 5179, 4957,
     67, 4513, 61, 4217, 3847, 3329, 3181, 43, 2663, 2441, 2293, 1997,
     1627, 11, 1553, 1109, 887, 739, 443, 73, 2, 13, 31, 127,
     257]
    smaller := [7] }

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked3 : passed table3 = true := by decide +kernel

-- The alternative with 19, 37 and 127 but without 31 is impossible.
set_option maxRecDepth 20000 in
private def table4 : Table :=
  { present := [3, 5, 7, 19, 37, 127]
    absent := [2, 13, 31, 257]
    floor := 263
    reasons := [(73,0,0), (443,3,5), (739,5,19), (887,3,5), (1109,3,5), (1553,3,5), (11,0,0), (1627,11,0),
     (1997,3,1), (2293,31,0), (2441,3,5), (2663,3,1), (43,0,0), (3181,43,0), (3329,3,1), (3847,13,0),
     (4217,3,5), (61,0,0), (4513,61,0), (67,0,0), (4957,67,0), (5179,5,19), (5623,19,37), (41,0,0),
     (6067,41,0), (83,0,0), (97,0,0), (139,0,0), (167,0,0), (181,0,0), (223,0,0), (251,0,0),
     (293,7,1), (307,11,0), (349,5,1), (419,3,5), (433,31,0), (461,3,5), (503,3,1), (587,7,1),
     (601,43,0), (23,0,0), (643,23,0), (727,13,0), (769,5,19), (797,3,5), (29,0,0), (811,29,0),
     (839,3,5), (853,61,0), (881,3,1), (937,67,0), (1021,73,0), (1049,5,1), (1063,19,37), (1091,3,5),
     (1217,3,5), (1231,11,0), (1259,3,1), (1301,3,5), (1399,5,1), (1427,3,5), (53,0,0), (1483,53,0),
     (1511,3,1), (1567,7,1), (1609,5,19), (1637,3,1), (1693,11,1), (1721,3,5), (1847,3,5), (1861,7,1),
     (1889,3,1), (1931,3,5), (1973,3,5), (71,0,0), (1987,71,0), (2029,5,19), (2099,5,1), (151,0,0),
     (2113,151,0), (2141,3,1), (2239,5,19), (2267,3,1), (163,0,0), (2281,163,0), (2309,3,5), (2351,7,1),
     (2393,3,1), (2477,3,5), (2617,11,0), (2659,5,19), (761,3,5), (1523,3,5), (2539,5,19), (3301,13,0),
     (5333,3,5), (6857,3,1), (7873,31,0), (10159,5,19), (10667,3,5), (12953,3,5), (14731,29,0), (15493,61,0),
     (16001,3,1), (16763,3,5), (18287,3,1), (18541,73,0)]
    rows := [(3,1730606,3), (5,1297887,6), (7,1143711,383), (19,1081497,4), (37,1027336,180),
     (127,1007979,152), (1777,1000668,11)]
    excluded := [18541, 18287, 16763, 16001, 15493, 14731, 12953, 10667, 10159, 7873, 6857, 5333,
     3301, 2539, 1523, 761, 2659, 2617, 2477, 2393, 2351, 2309, 2281, 163,
     2267, 2239, 2141, 2113, 151, 2099, 2029, 1987, 71, 1973, 1931, 1889,
     1861, 1847, 1721, 1693, 1637, 1609, 1567, 1511, 1483, 53, 1427, 1399,
     1301, 1259, 1231, 1217, 1091, 1063, 1049, 1021, 937, 881, 853, 839,
     811, 29, 797, 769, 727, 643, 23, 601, 587, 503, 461, 433,
     419, 349, 307, 293, 251, 223, 181, 167, 139, 97, 83, 6067,
     41, 5623, 5179, 4957, 67, 4513, 61, 4217, 3847, 3329, 3181, 43,
     2663, 2441, 2293, 1997, 1627, 11, 1553, 1109, 887, 739, 443, 73,
     2, 13, 31, 257]
    smaller := [7, 37] }

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked4 : passed table4 = true := by decide +kernel

-- With 19 and 31, omitting 223 would force 433.
set_option maxRecDepth 20000 in
private def table5 : Table :=
  { present := [3, 5, 7, 19, 31]
    absent := [2, 13, 223, 257, 433]
    floor := 152
    reasons := [(37,0,0), (113,0,0), (151,0,0), (227,3,5), (379,5,19), (569,3,5), (683,3,1), (29,0,0),
     (41,0,0), (83,0,0), (97,0,0), (139,0,0), (167,3,5), (181,13,0), (251,3,1), (293,7,1),
     (11,0,0), (307,11,0), (349,5,1), (419,3,5), (461,3,5), (503,3,1), (587,7,1), (43,0,0),
     (601,43,0), (23,0,0), (643,23,0), (727,13,0), (769,5,19), (797,3,5), (811,29,0), (839,3,5),
     (61,0,0), (853,61,0), (881,3,1), (67,0,0), (937,67,0), (73,0,0), (1021,73,0), (1049,5,1),
     (1091,3,5), (1217,3,5), (1231,11,0), (1259,3,1), (1301,3,5), (1399,5,1), (1427,3,5), (53,0,0),
     (1483,53,0), (1511,3,1), (1553,3,5), (1567,7,1), (1609,5,19), (1637,3,1), (1693,11,1), (1721,3,5),
     (127,0,0), (1777,127,0), (557,3,1), (619,5,19), (743,3,5), (929,3,5)]
    rows := [(3,1689058,4), (5,1266726,8), (7,1144143,255), (19,1055530,39), (31,1033722,46),
     (607,1002668,4), (991,1001331,7), (1063,1001046,18), (1213,1000929,16)]
    excluded := [929, 743, 619, 557, 1777, 127, 1721, 1693, 1637, 1609, 1567, 1553,
     1511, 1483, 53, 1427, 1399, 1301, 1259, 1231, 1217, 1091, 1049, 1021,
     73, 937, 67, 881, 853, 61, 839, 811, 797, 769, 727, 643,
     23, 601, 43, 587, 503, 461, 419, 349, 307, 11, 293, 251,
     181, 167, 139, 97, 83, 41, 29, 683, 569, 379, 227, 151,
     113, 37, 2, 13, 223, 257, 433]
    smaller := [7] }

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked5 : passed table5 = true := by decide +kernel

-- The alternative with 433 but without 223 is impossible.
set_option maxRecDepth 20000 in
private def table6 : Table :=
  { present := [3, 5, 7, 19, 31, 433]
    absent := [2, 13, 223, 257]
    floor := 235
    reasons := [(37,0,0), (113,0,0), (151,0,0), (227,0,0), (379,5,19), (569,3,5), (16981,7,433), (36389,3,5),
     (683,3,1), (29,0,0), (41,0,0), (83,0,0), (97,0,0), (139,0,0), (167,0,0), (181,0,0),
     (251,3,1), (293,7,1), (307,7,433), (349,5,1), (419,3,5), (48481,7,433), (461,3,5), (503,3,1),
     (587,7,1), (601,7,433), (643,7,433), (727,7,433), (61,0,0), (557,3,1), (619,5,19), (743,3,5),
     (929,3,5), (991,31,433), (1301,3,5), (1487,3,5), (1549,5,1), (2293,31,433), (2417,3,5), (2789,3,1),
     (2851,31,433), (3037,7,1), (3347,3,1), (3533,3,5), (3719,3,5), (3967,31,433), (4091,3,5), (4153,31,433),
     (4339,5,19), (4463,3,1), (4649,5,1), (5021,3,1), (5393,3,5), (5641,7,433), (5827,31,433), (6199,5,1),
     (6323,3,5), (6571,31,433), (7129,5,19), (7253,3,1), (7687,31,1), (7873,31,433), (8059,5,19), (8369,3,1),
     (8431,31,433), (8741,3,5), (8803,31,433), (9547,7,433), (9733,31,433), (9857,3,5), (10477,13,1), (10601,3,1),
     (10663,31,433), (10973,3,5), (11159,3,1), (11593,31,433), (11717,3,1), (11779,5,19), (11903,3,5), (12647,3,5),
     (13267,31,433), (13577,3,5), (13763,3,5), (14011,31,433), (14197,31,433), (14321,3,5), (14879,3,5), (15313,31,433),
     (15809,3,5), (16057,7,433), (16553,3,5), (16987,31,433), (17359,5,19), (17483,3,5), (17669,3,5), (18041,3,5),
     (18289,5,19), (18413,3,1), (18661,7,433), (19157,3,5), (19219,31,1), (19777,31,433), (19963,7,433), (20149,5,1),
     (20521,31,433), (20707,31,433), (21017,3,5), (22133,3,5), (22381,19,1), (22567,7,433), (22691,3,5), (22877,3,1),
     (23063,31,1), (23311,31,433), (23497,31,433), (23869,5,19), (23993,3,1), (24179,3,5), (24551,3,1), (24799,5,1),
     (24923,3,5), (25171,7,433), (25357,31,433), (25667,3,1), (26597,3,5), (26783,3,1), (27031,31,433), (27527,3,5),
     (27961,31,433), (28643,3,5), (29077,7,433), (29201,3,5), (29387,3,5), (29573,3,1), (29759,3,5), (30689,3,1),
     (30937,31,433), (31123,31,433), (31247,3,1), (31991,3,5), (32363,3,1), (32611,31,433), (32797,23,1), (32983,7,433),
     (33107,3,5), (33479,3,1), (33851,3,5), (34471,31,433), (34781,3,5), (34843,31,433), (35153,3,1), (35339,3,5),
     (35401,31,433), (35897,3,5), (36083,3,5), (36269,3,1), (37013,3,5), (37199,5,1), (37447,31,433), (37571,3,5),
     (37633,31,433), (38377,31,433), (38501,3,1), (38749,5,1), (38873,3,5), (39679,5,19), (39989,3,5), (40237,31,433),
     (40361,31,1), (40423,31,433), (40609,5,19), (41539,5,19), (41849,3,1), (41911,13,1), (42221,3,5), (42283,31,1),
     (42407,3,1), (42841,31,433), (43151,3,5), (43399,5,1), (44267,3,5), (44453,3,5), (44701,7,433), (44887,31,433),
     (45197,3,1), (45259,5,19), (45569,7,1), (45631,31,433), (45817,31,433), (46499,5,1), (46747,31,433), (46933,31,433),
     (47057,3,5), (47119,5,19), (47491,31,433), (48049,5,1), (48731,3,5), (49103,3,1), (49537,31,433), (50033,3,5),
     (50591,3,5), (50777,3,1), (50839,5,19), (51521,3,5), (127,0,0)]
    rows := [(3,1688585,4), (5,1266420,8), (7,1145928,107), (19,1055329,42), (31,1032298,1668),
     (433,1002665,14), (607,1002538,4), (1213,1000864,42), (3463,1000329,15)]
    excluded := [127, 51521, 50839, 50777, 50591, 50033, 49537, 49103, 48731, 48049, 47491, 47119,
     47057, 46933, 46747, 46499, 45817, 45631, 45569, 45259, 45197, 44887, 44701, 44453,
     44267, 43399, 43151, 42841, 42407, 42283, 42221, 41911, 41849, 41539, 40609, 40423,
     40361, 40237, 39989, 39679, 38873, 38749, 38501, 38377, 37633, 37571, 37447, 37199,
     37013, 36269, 36083, 35897, 35401, 35339, 35153, 34843, 34781, 34471, 33851, 33479,
     33107, 32983, 32797, 32611, 32363, 31991, 31247, 31123, 30937, 30689, 29759, 29573,
     29387, 29201, 29077, 28643, 27961, 27527, 27031, 26783, 26597, 25667, 25357, 25171,
     24923, 24799, 24551, 24179, 23993, 23869, 23497, 23311, 23063, 22877, 22691, 22567,
     22381, 22133, 21017, 20707, 20521, 20149, 19963, 19777, 19219, 19157, 18661, 18413,
     18289, 18041, 17669, 17483, 17359, 16987, 16553, 16057, 15809, 15313, 14879, 14321,
     14197, 14011, 13763, 13577, 13267, 12647, 11903, 11779, 11717, 11593, 11159, 10973,
     10663, 10601, 10477, 9857, 9733, 9547, 8803, 8741, 8431, 8369, 8059, 7873,
     7687, 7253, 7129, 6571, 6323, 6199, 5827, 5641, 5393, 5021, 4649, 4463,
     4339, 4153, 4091, 3967, 3719, 3533, 3347, 3037, 2851, 2789, 2417, 2293,
     1549, 1487, 1301, 991, 929, 743, 619, 557, 61, 727, 643, 601,
     587, 503, 461, 48481, 419, 349, 307, 293, 251, 181, 167, 139,
     97, 83, 41, 29, 683, 36389, 16981, 569, 379, 227, 151, 113,
     37, 2, 13, 223, 257]
    smaller := [7, 19] }

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked6 : passed table6 = true := by decide +kernel

-- With 19, 31 and 223, at least one of 607 and 991 must occur.
set_option maxRecDepth 20000 in
private def table7 : Table :=
  { present := [3, 5, 7, 19, 31, 223]
    absent := [2, 13, 257, 607, 991]
    floor := 477
    reasons := [(37,0,0), (113,0,0), (151,0,0), (227,0,0), (379,0,0), (569,3,5), (683,3,1), (797,3,5),
     (911,3,5), (1063,7,223), (17,0,0), (1291,17,0), (1367,3,1), (1481,3,5), (1709,3,1), (23,0,0),
     (1747,23,0), (1823,3,5), (1861,7,1), (2089,5,19), (29,0,0), (2203,29,0), (2393,3,1), (2621,3,5),
     (2659,5,19), (2887,19,1), (2963,3,5), (79,0,0), (3001,79,0), (3191,3,5), (3229,5,19), (11,0,0),
     (3343,11,0), (3457,7,223), (3533,3,5), (47,0,0), (3571,47,0), (3761,3,1), (3989,3,5), (53,0,0),
     (4027,53,0), (4217,3,5), (59,0,0), (4483,59,0), (4597,11,1), (4673,3,5), (4787,3,1), (5167,17,0),
     (139,0,0), (5281,139,0), (5471,3,1), (5623,37,0), (5737,151,0), (5813,3,1), (5851,7,223), (5927,3,5),
     (6079,5,19), (6269,3,5), (6421,13,1), (89,0,0), (6763,89,0), (6991,23,0), (7219,19,1), (193,0,0),
     (7333,193,0), (7523,3,1), (199,0,0), (7561,199,0), (7789,5,19), (211,0,0), (8017,211,0), (8093,3,5),
     (8663,19,1), (8929,5,19), (9043,7,223), (241,0,0), (9157,241,0), (9461,3,5), (9613,11,0), (9689,3,5),
     (9803,3,5), (10069,5,19), (10259,3,1), (10487,3,5), (10601,3,1), (10639,5,19), (283,0,0), (10753,283,0),
     (10867,11,0), (11057,3,5), (11171,7,1), (11399,5,1), (11437,7,223), (11551,19,1), (11779,5,19), (11969,3,1),
     (12007,79,0), (12197,3,5), (12539,3,5), (331,0,0), (12577,331,0), (12653,3,1), (12919,5,19), (13033,7,1),
     (13109,3,5), (173,0,0), (13147,173,0), (13337,3,1), (13451,3,5), (13679,3,1), (13831,7,223), (13907,3,5),
     (373,0,0), (14173,373,0), (14249,5,1), (14401,379,0), (14591,3,5), (14629,5,19), (15161,19,1), (15199,5,1),
     (15313,13,0), (15427,7,223), (409,0,0), (15541,409,0), (15731,3,1), (15959,3,5), (16073,3,1), (16111,53,0),
     (16187,3,5), (16301,3,5), (16339,5,19), (433,0,0), (16453,433,0), (16529,3,5), (109,0,0), (16567,109,0),
     (16871,3,5), (17099,3,1), (17137,11,0), (17327,19,1), (17669,3,5), (233,0,0), (17707,233,0), (17783,3,1),
     (18049,5,1), (18353,3,5), (19037,3,5), (19379,3,5), (19417,7,223), (19759,5,19), (19949,5,1), (20063,3,5),
     (20101,23,1), (20177,3,1), (269,0,0), (20443,269,0), (20747,3,5), (20899,5,1), (21013,7,223), (21089,3,5),
     (21317,3,5), (21773,3,5), (22039,5,19), (22153,11,0), (22229,3,1), (22343,7,1), (22381,19,1), (22571,3,1),
     (23027,3,5), (307,0,0), (613,307,0), (23293,613,0), (23369,3,5), (631,79,0), (23977,631,0), (317,0,0),
     (24091,317,0), (24281,3,1), (24509,3,5), (24547,19,1), (24623,3,1), (24851,3,5), (24889,5,19), (41,0,0),
     (83,0,0), (97,0,0), (167,0,0), (181,0,0), (64187,3,1), (3121,7,223), (251,0,0), (293,0,0),
     (349,0,0), (61,0,0), (557,3,1), (619,5,19), (743,3,5), (929,3,5), (1301,3,5), (1487,3,5),
     (1549,5,1), (2293,37,0), (2417,3,5), (2789,3,1), (2851,23,0), (3037,7,1), (3347,3,1), (3719,3,5),
     (4091,3,5), (67,0,0), (4153,67,0), (4339,5,19), (4463,3,1), (127,0,0)]
    rows := [(3,1684363,4), (5,1263267,8), (7,1148667,57), (19,1052716,1313), (31,1032704,150),
     (223,1005077,16), (1783,1000583,51), (3967,1000425,3), (7933,1000165,7), (19531,1000073,5)]
    excluded := [127, 4463, 4339, 4153, 67, 4091, 3719, 3347, 3037, 2851, 2789, 2417,
     2293, 1549, 1487, 1301, 929, 743, 619, 557, 61, 349, 293, 251,
     3121, 64187, 181, 167, 97, 83, 41, 24889, 24851, 24623, 24547, 24509,
     24281, 24091, 317, 23977, 631, 23369, 23293, 613, 307, 23027, 22571, 22381,
     22343, 22229, 22153, 22039, 21773, 21317, 21089, 21013, 20899, 20747, 20443, 269,
     20177, 20101, 20063, 19949, 19759, 19417, 19379, 19037, 18353, 18049, 17783, 17707,
     233, 17669, 17327, 17137, 17099, 16871, 16567, 109, 16529, 16453, 433, 16339,
     16301, 16187, 16111, 16073, 15959, 15731, 15541, 409, 15427, 15313, 15199, 15161,
     14629, 14591, 14401, 14249, 14173, 373, 13907, 13831, 13679, 13451, 13337, 13147,
     173, 13109, 13033, 12919, 12653, 12577, 331, 12539, 12197, 12007, 11969, 11779,
     11551, 11437, 11399, 11171, 11057, 10867, 10753, 283, 10639, 10601, 10487, 10259,
     10069, 9803, 9689, 9613, 9461, 9157, 241, 9043, 8929, 8663, 8093, 8017,
     211, 7789, 7561, 199, 7523, 7333, 193, 7219, 6991, 6763, 89, 6421,
     6269, 6079, 5927, 5851, 5813, 5737, 5623, 5471, 5281, 139, 5167, 4787,
     4673, 4597, 4483, 59, 4217, 4027, 53, 3989, 3761, 3571, 47, 3533,
     3457, 3343, 11, 3229, 3191, 3001, 79, 2963, 2887, 2659, 2621, 2393,
     2203, 29, 2089, 1861, 1823, 1747, 23, 1709, 1481, 1367, 1291, 17,
     1063, 911, 797, 683, 569, 379, 227, 151, 113, 37, 2, 13,
     257, 607, 991]
    smaller := [] }

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked7 : passed table7 = true := by decide +kernel

private theorem required_mem {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h257 : 257 ∉ P)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 2 ≤ e)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∉ P)
    (halt : 19 ∈ P ∨ 31 ∈ P) :
    19 ∈ P ∧ 31 ∈ P ∧ 223 ∈ P ∧ (607 ∈ P ∨ 991 ∈ P) := by
  have h2 : 2 ∉ P := fun hx => (hP 2 hx).2 rfl
  have case1 (d31 : 31 ∈ P) (d19 : 19 ∉ P) : False := by
    apply impossible_table hP E hm he table1 checked1
    · intro q hq
      change q ∈ ([3, 5, 7, 31] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 13, 19, 257] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have case2 (d19 : 19 ∈ P) (d31 : 31 ∉ P) (d37 : 37 ∉ P) : False := by
    apply impossible_table hP E hm he table2 checked2
    · intro q hq
      change q ∈ ([3, 5, 7, 19] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 13, 31, 37, 257] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
  have case3 (d19 : 19 ∈ P) (d37 : 37 ∈ P) (d31 : 31 ∉ P) (d127 : 127 ∉ P) : False := by
    apply impossible_table hP E hm he table3 checked3
    · intro q hq
      change q ∈ ([3, 5, 7, 19, 37] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 13, 31, 127, 257] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
  have case4 (d19 : 19 ∈ P) (d37 : 37 ∈ P) (d127 : 127 ∈ P) (d31 : 31 ∉ P) : False := by
    apply impossible_table hP E hm he table4 checked4
    · intro q hq
      change q ∈ ([3, 5, 7, 19, 37, 127] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 13, 31, 257] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have case5 (d19 : 19 ∈ P) (d31 : 31 ∈ P) (d223 : 223 ∉ P) (d433 : 433 ∉ P) : False := by
    apply impossible_table hP E hm he table5 checked5
    · intro q hq
      change q ∈ ([3, 5, 7, 19, 31] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 13, 223, 257, 433] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
  have case6 (d19 : 19 ∈ P) (d31 : 31 ∈ P) (d433 : 433 ∈ P) (d223 : 223 ∉ P) : False := by
    apply impossible_table hP E hm he table6 checked6
    · intro q hq
      change q ∈ ([3, 5, 7, 19, 31, 433] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 13, 223, 257] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have case7 (d19 : 19 ∈ P) (d31 : 31 ∈ P) (d223 : 223 ∈ P) (d607 : 607 ∉ P) (d991 : 991 ∉ P) : False := by
    apply impossible_table hP E hm he table7 checked7
    · intro q hq
      change q ∈ ([3, 5, 7, 19, 31, 223] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro q hq
      change q ∈ ([2, 13, 257, 607, 991] : List ℕ) at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
  have h19 : 19 ∈ P := by
    by_contra hn
    exact case1 (halt.resolve_left hn) hn
  have h31 : 31 ∈ P := by
    by_contra hn
    by_cases h37 : 37 ∈ P
    · by_cases h127 : 127 ∈ P
      · exact case4 h19 h37 h127 hn
      · exact case3 h19 h37 hn h127
    · exact case2 h19 hn h37
  have h223 : 223 ∈ P := by
    by_contra hn
    by_cases h433 : 433 ∈ P
    · exact case6 h19 h31 h433 hn
    · exact case5 h19 h31 hn h433
  refine ⟨h19, h31, h223, ?_⟩
  by_cases h607 : 607 ∈ P
  · exact Or.inl h607
  refine Or.inr ?_
  by_contra h991
  exact case7 h19 h31 h223 h607 h991

-- With m = 8, the required factors use up the available power of two.
-- If 19 occurs this determines P exactly, and its balance equation is inconsistent.
private theorem exponent_two_ne_eight {e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ 8 + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (8 + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (halt : 19 ∈ P ∨ 31 ∈ P) : False := by
  have hodd : (257 ^ e) % 2 = 1 := by simp [Nat.pow_mod]
  have h2 : 2 ∣ (2 ^ 8 + 1) * (1 + 257 ^ e) :=
    (show 2 ∣ 1 + 257 ^ e by omega).mul_left _
  have budget {S : Finset ℕ} (hs : S ⊆ P) : ¬ 512 ∣ ∏ s ∈ S, (s + 1) := by
    intro hd
    have hbig := hd.trans (Finset.prod_dvd_prod_of_subset _ _ (fun s => s + 1) hs)
    have h := mul_dvd_mul h2 hbig
    exact not_two_pow_dvd hP (by omega) E h
  rcases halt with h19 | h31
  · let S : Finset ℕ := {3,5,7,19}
    have sub : S ⊆ P := by
      intro r hr
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> assumption
    have v : ∏ s ∈ S, (s+1) = 3840 := by decide +kernel
    have u : ∏ s ∈ S, s = 1995 := by decide +kernel
    have eq : P = S := Finset.Subset.antisymm (by
      intro q hq
      by_contra hn
      apply budget (Finset.insert_subset hq sub)
      rw [Finset.prod_insert hn, v]
      have heven : 2 ∣ q+1 := by
        obtain ⟨t, ht⟩ := (hP q hq).1.odd_of_ne_two (hP q hq).2
        omega
      exact mul_dvd_mul heven (by decide : 256 ∣ 3840)) sub
    rw [eq,v,u] at E
    omega
  · have sub : ({3,5,7,31} : Finset ℕ) ⊆ P := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> assumption
    exact budget sub (by decide +kernel)

-- When e/d is odd, every prime factor of 257^d+1 must occur in P. For
-- d = 32, 64, 128, 256, 512 the indicated prime would reuse a divisor of
-- 5+1 or 19+1, either directly or through 23 dividing 7681+1.
private theorem exponent_lift {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∈ P) (h19 : 19 ∈ P) (h32 : 32 ∣ e) : 1024 ∣ e := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨clos, _, unique, _, _, _, source, _⟩ := facts hP hK E
  have no3 {q : ℕ} (ne : q ≠ 5) (hd : 3 ∣ q + 1) : q ∉ P :=
    fun hq => ne (unique 3 Nat.prime_three (by decide) (by decide) q hq 5 h5 hd (by decide))
  have no5 {q : ℕ} (ne : q ≠ 19) (hd : 5 ∣ q + 1) : q ∉ P :=
    fun hq => ne (unique 5 (by norm_num) (by decide) (by decide) q hq 19 h19 hd (by decide))
  have n7681 : 7681 ∉ P := fun hq => no3 (q := 23) (by decide) (by decide)
    (clos 23 (by norm_num) (by decide) (by decide) 7681 hq (by decide))
  have lift {d q : ℕ} (hd : d ∣ e) (pq : q.Prime) (q2 : q ≠ 2)
      (q257 : q ∉ ({257} : Finset ℕ)) (out : q ∉ P) (hq : q ∣ 257 ^ d + 1) : d * 2 ∣ e := by
    obtain ⟨k, rfl⟩ := hd
    rcases Nat.even_or_odd k with heven | hodd
    · obtain ⟨t, ht⟩ := heven
      exact ⟨t, by rw [ht]; ring⟩
    · have hpow : 257 ^ d + 1 ∣ 257 ^ (d * k) + 1 := by
        simpa only [pow_mul, one_pow] using hodd.nat_add_dvd_pow_add_pow (257 ^ d) 1
      exact (out (source q pq q2 q257 (by simpa only [Nat.add_comm 1] using hq.trans hpow))).elim
  have d64 : 64 ∣ e := lift (d := 32) (q := 65537) h32 (by norm_num) (by decide) (by decide)
    (no3 (by decide) (by decide)) (by decide +kernel)
  have d128 : 128 ∣ e := lift (d := 64) (q := 769) d64 (by norm_num) (by decide) (by decide)
    (no5 (by decide) (by decide)) (by decide +kernel)
  have d256 : 256 ∣ e := lift (d := 128) (q := 7681) d128 (by norm_num) (by decide) (by decide)
    n7681 (by decide +kernel)
  have d512 : 512 ∣ e := lift (d := 256) (q := 25601) d256 (by norm_num) (by decide) (by decide)
    (no3 (by decide) (by decide)) (by decide +kernel)
  exact lift (d := 512) (q := 40961) d512 (by norm_num) (by decide) (by decide)
    (no3 (by decide) (by decide)) (by decide +kernel)

/-- The extra simple primes are at least 2223 in the 607 family and at least 920
in the 991 family. In particular the two survivors are mutually exclusive. -/
theorem forced_support {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) (hm : 24 ≤ padicValNat 2 n ∨ padicValNat 2 n % 16 = 8)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h13 : ¬ 13 ∣ n) (halt : 19 ∣ n ∨ 31 ∣ n) :
    19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ (32 ∣ n.factorization 257 → 1024 ∣ n.factorization 257) ∧
    ((607 ∣ n ∧ ∀ r : ℕ, r.Prime → r ∣ n → r ≠ 2 → r ≠ 257 →
      r ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) → 2223 ≤ r) ∨
      (991 ∣ n ∧ ∀ r : ℕ, r.Prime → r ∣ n → r ≠ 2 → r ≠ 257 →
      r ∉ ({3, 5, 7, 19, 31, 223, 991} : Finset ℕ) → 920 ≤ r)) := by
  have hn := h.2.ne'
  have hz : Nat.Prime 257 := by norm_num
  have hzsq := ((hS 257).mpr rfl).2.2
  have he : 2 ≤ n.factorization 257 := (hz.pow_dvd_iff_le_factorization hn).mp hzsq
  have hzmem := Nat.mem_primeFactors.mpr ⟨hz, (dvd_pow_self 257 two_ne_zero).trans hzsq, hn⟩
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 257 → n.factorization p = 1 := by
    intro p hp hp2 hpz
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    by_contra hbad
    exact hpz ((hS p).mp ⟨hprime, hp2, (hprime.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩)
  obtain ⟨hP, E⟩ := kernel_balance_one h hzmem (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
  have dvd_of_mem {q : ℕ} (hq : q ∈ P) : q ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).2
  have mem_of_dvd {q : ℕ} (pq : q.Prime) (h2 : q ≠ 2) (hz : q ≠ 257) (hq : q ∣ n) : q ∈ P := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨pq, hq, hn⟩⟩,
      fun h => hz (Finset.mem_singleton.mp h)⟩
  have h257 : 257 ∉ P := by simp [P]
  have toP {q : ℕ} (hprime : q.Prime) (h2 : q ≠ 2) (hz : q ≠ 257) : q ∣ n → q ∈ P :=
    mem_of_dvd hprime h2 hz
  have m3 := toP (by norm_num) (by decide) (by decide) h3
  have m5 := toP (by norm_num) (by decide) (by decide) h5
  have m7 := toP (by norm_num) (by decide) (by decide) h7
  have altP := halt.imp (toP (by norm_num) (by decide) (by decide)) (toP (by norm_num) (by decide) (by decide))
  have hlarge : 24 ≤ padicValNat 2 n := by
    rcases hm with h | h
    · exact h
    by_contra! hlt
    have heq : padicValNat 2 n = 8 := by omega
    rw [heq] at E
    exact exponent_two_ne_eight hP E m3 m5 m7 altP
  obtain ⟨a,b,c,x⟩ := required_mem hP h257 E hlarge he m3 m5 m7 (fun hx => h13 (dvd_of_mem hx)) altP
  refine ⟨dvd_of_mem a, dvd_of_mem b, dvd_of_mem c, exponent_lift hP E m5 a, ?_⟩
  rcases x with hx | hx
  · refine Or.inl ⟨dvd_of_mem hx, ?_⟩
    intro r pr hd h2 hz hr
    have hsub : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hab := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.S_abund hP (by positivity : 0 < 257 ^ n.factorization 257)
      (by omega : 257 ^ n.factorization 257 ≤ 1 + 257 ^ n.factorization 257) E
      (Finset.insert_subset (toP pr h2 hz hd) hsub)
    have hu : ∏ s ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (s + 1) = 16735272960 := by decide +kernel
    have hv : ∏ s ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), s = 8371401045 := by decide +kernel
    rw [Finset.prod_insert hr, Finset.prod_insert hr, hu, hv] at hab
    omega
  · refine Or.inr ⟨dvd_of_mem hx, ?_⟩
    intro r pr hd h2 hz hr
    have hsub : ({3, 5, 7, 19, 31, 223, 991} : Finset ℕ) ⊆ P := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hab := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.S_abund hP (by positivity : 0 < 257 ^ n.factorization 257)
      (by omega : 257 ^ n.factorization 257 ≤ 1 + 257 ^ n.factorization 257) E
      (Finset.insert_subset (toP pr h2 hz hd) hsub)
    have hu : ∏ s ∈ ({3, 5, 7, 19, 31, 223, 991} : Finset ℕ), (s + 1) = 27304919040 := by decide +kernel
    have hv : ∏ s ∈ ({3, 5, 7, 19, 31, 223, 991} : Finset ℕ), s = 13667312085 := by decide +kernel
    rw [Finset.prod_insert hr, Finset.prod_insert hr, hu, hv] at hab
    omega

end OMA.Rob257Support.Base


/-
A support refinement for the 607 family. Assemble the actual Common,
LargeSuccessors, Tails, and Finish components before this file.
The parent path-product and leaf estimates are used with their full hypotheses.
The forced core is the one published by wtho704 in commit
ca07a99b154493d9cd942f8e17de91f8606f48db; no full H2 closure is claimed here.
-/

namespace OMA.Rob257Support

open OMA.Rob257H1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def core607 : Finset ℕ := {3, 5, 7, 19, 31, 223, 607}

def avoid223 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma avoid223_spec : ∀ r ∈ avoid223, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r ≤ 2222 ∧ (r < 223 ∨ r ∉ core607 ∨ r ∈ (∅ : Finset ℕ)) := by
  simp only [avoid223, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  norm_num [core607]

private lemma guard223_block0 : ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block0 : ∀ u : Fin 64,
    (0 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), ¬ r ∣ 223 * (0 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (0 + (u : ℕ)) →
    0 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256} : Finset ℕ) := by
  decide +kernel

private lemma guard223_block1 : ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block1 : ∀ u : Fin 64,
    (64 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ), ¬ r ∣ 223 * (64 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (64 + (u : ℕ)) →
    64 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256} : Finset ℕ) := by
  decide +kernel

private lemma guard223_block2 : ({3, 5, 7, 11, 17, 19, 23, 37, 41, 43, 47, 67, 71, 73, 79, 83, 89} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block2 : ∀ u : Fin 64,
    (128 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 17, 19, 23, 37, 41, 43, 47, 67, 71, 73, 79, 83, 89} : Finset ℕ), ¬ r ∣ 223 * (128 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (128 + (u : ℕ)) →
    128 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256} : Finset ℕ) := by
  decide +kernel

private lemma guard223_block3 : ({3, 5, 7, 11, 13, 29, 31, 53, 59, 61, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block3 : ∀ u : Fin 64,
    (192 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 29, 31, 53, 59, 61, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ), ¬ r ∣ 223 * (192 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (192 + (u : ℕ)) →
    192 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256} : Finset ℕ) := by
  decide +kernel

private lemma guard223_block4 : ({3, 5, 7, 11, 17, 67, 71, 73, 131, 137, 139} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block4 : ∀ u : Fin 38,
    (256 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 17, 67, 71, 73, 131, 137, 139} : Finset ℕ), ¬ r ∣ 223 * (256 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (256 + (u : ℕ)) →
    256 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223 : ∀ t : Fin 294, (t : ℕ) % 2 = 0 →
    (∀ r ∈ avoid223, ¬ r ∣ 223 * (t : ℕ)) →
    ¬ 223 * 223 ∣ 223 * (t : ℕ) →
    (t : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256} : Finset ℕ) := by
  intro t heven ha hs
  by_cases h0 : (t : ℕ) < 64
  · have hu : (t : ℕ) - 0 < 64 := by omega
    have heq : 0 + ((t : ℕ) - 0) = (t : ℕ) := by omega
    have h := classify223_block0 ⟨(t : ℕ) - 0, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block0 hr)) hs
  by_cases h1 : (t : ℕ) < 128
  · have hu : (t : ℕ) - 64 < 64 := by omega
    have heq : 64 + ((t : ℕ) - 64) = (t : ℕ) := by omega
    have h := classify223_block1 ⟨(t : ℕ) - 64, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block1 hr)) hs
  by_cases h2 : (t : ℕ) < 192
  · have hu : (t : ℕ) - 128 < 64 := by omega
    have heq : 128 + ((t : ℕ) - 128) = (t : ℕ) := by omega
    have h := classify223_block2 ⟨(t : ℕ) - 128, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block2 hr)) hs
  by_cases h3 : (t : ℕ) < 256
  · have hu : (t : ℕ) - 192 < 64 := by omega
    have heq : 192 + ((t : ℕ) - 192) = (t : ℕ) := by omega
    have h := classify223_block3 ⟨(t : ℕ) - 192, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block3 hr)) hs
  have hu : (t : ℕ) - 256 < 38 := by omega
  have heq : 256 + ((t : ℕ) - 256) = (t : ℕ) := by omega
  have h := classify223_block4 ⟨(t : ℕ) - 256, hu⟩
  rw [heq] at h
  exact h heven (fun r hr => ha r (guard223_block4 hr)) hs

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma table223 : ∀ t : Fin 294,
    (∀ r ∈ avoid223, ¬ r ∣ 223 * (t : ℕ)) →
    ¬ 223 * 223 ∣ 223 * (t : ℕ) →
    (223 * (t : ℕ) - 1).Prime →
    223 * (t : ℕ) - 1 ∈ ({1783} : Finset ℕ) := by
  intro t ha hs hp
  have heven : (t : ℕ) % 2 = 0 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have ht := classify223 t heven ha hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with ht | ht | ht | ht | ht | ht | ht | ht
  all_goals norm_num [ht] at hp
  all_goals norm_num [ht]

def avoid31 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 227, 229, 233, 239, 241, 251, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma avoid31_spec : ∀ r ∈ avoid31, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r ≤ 2222 ∧ (r < 31 ∨ r ∉ core607 ∨ r ∈ (∅ : Finset ℕ)) := by
  simp only [avoid31, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  norm_num [core607]

private lemma guard31_block0 : ({3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block0 : ∀ u : Fin 64,
    (0 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ), ¬ r ∣ 31 * (0 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (0 + (u : ℕ)) →
    0 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block1 : ({3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block1 : ∀ u : Fin 64,
    (64 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ), ¬ r ∣ 31 * (64 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (64 + (u : ℕ)) →
    64 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block2 : ({3, 5, 7, 11, 17, 19, 23, 37, 41, 43, 47, 67, 71, 73, 79, 83, 89} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block2 : ∀ u : Fin 64,
    (128 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 17, 19, 23, 37, 41, 43, 47, 67, 71, 73, 79, 83, 89} : Finset ℕ), ¬ r ∣ 31 * (128 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (128 + (u : ℕ)) →
    128 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block3 : ({3, 5, 7, 11, 13, 29, 53, 59, 61, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block3 : ∀ u : Fin 64,
    (192 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 29, 53, 59, 61, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ), ¬ r ∣ 31 * (192 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (192 + (u : ℕ)) →
    192 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block4 : ({3, 5, 7, 11, 17, 19, 37, 67, 71, 73, 79, 131, 137, 139, 149, 151, 157} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block4 : ∀ u : Fin 64,
    (256 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 17, 19, 37, 67, 71, 73, 79, 131, 137, 139, 149, 151, 157} : Finset ℕ), ¬ r ∣ 31 * (256 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (256 + (u : ℕ)) →
    256 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block5 : ({3, 5, 7, 11, 13, 23, 41, 43, 47, 83, 89, 163, 167, 173, 179, 181, 191} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block5 : ∀ u : Fin 64,
    (320 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 23, 41, 43, 47, 83, 89, 163, 167, 173, 179, 181, 191} : Finset ℕ), ¬ r ∣ 31 * (320 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (320 + (u : ℕ)) →
    320 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block6 : ({3, 5, 7, 11, 13, 53, 97, 101, 103, 107, 109, 193, 197, 199, 211} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block6 : ∀ u : Fin 64,
    (384 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 53, 97, 101, 103, 107, 109, 193, 197, 199, 211} : Finset ℕ), ¬ r ∣ 31 * (384 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (384 + (u : ℕ)) →
    384 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block7 : ({3, 5, 7, 11, 13, 29, 59, 61, 113, 127, 227, 229, 233, 239, 241, 251} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block7 : ∀ u : Fin 64,
    (448 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 29, 59, 61, 113, 127, 227, 229, 233, 239, 241, 251} : Finset ℕ), ¬ r ∣ 31 * (448 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (448 + (u : ℕ)) →
    448 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block8 : ({3, 5, 7, 11, 17, 67, 71, 131, 137, 139, 263, 269, 271, 277, 281, 283} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block8 : ∀ u : Fin 64,
    (512 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 17, 67, 71, 131, 137, 139, 263, 269, 271, 277, 281, 283} : Finset ℕ), ¬ r ∣ 31 * (512 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (512 + (u : ℕ)) →
    512 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block9 : ({3, 5, 7, 11, 13, 17, 19, 37, 73, 79, 149, 151, 157, 293, 307, 311, 313, 317} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block9 : ∀ u : Fin 64,
    (576 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 37, 73, 79, 149, 151, 157, 293, 307, 311, 313, 317} : Finset ℕ), ¬ r ∣ 31 * (576 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (576 + (u : ℕ)) →
    576 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block10 : ({3, 5, 7, 13, 17, 41, 43, 83, 163, 167, 173, 331, 337, 347, 349} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block10 : ∀ u : Fin 64,
    (640 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 13, 17, 41, 43, 83, 163, 167, 173, 331, 337, 347, 349} : Finset ℕ), ¬ r ∣ 31 * (640 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (640 + (u : ℕ)) →
    640 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block11 : ({3, 5, 7, 11, 13, 19, 23, 47, 89, 179, 181, 191, 353, 359, 367, 373, 379, 383} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block11 : ∀ u : Fin 64,
    (704 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 19, 23, 47, 89, 179, 181, 191, 353, 359, 367, 373, 379, 383} : Finset ℕ), ¬ r ∣ 31 * (704 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (704 + (u : ℕ)) →
    704 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block12 : ({3, 5, 7, 11, 17, 97, 101, 103, 193, 197, 199, 389, 397, 401, 409} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block12 : ∀ u : Fin 64,
    (768 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 17, 97, 101, 103, 193, 197, 199, 389, 397, 401, 409} : Finset ℕ), ¬ r ∣ 31 * (768 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (768 + (u : ℕ)) →
    768 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block13 : ({3, 5, 7, 11, 13, 19, 53, 107, 109, 211, 419, 421, 431, 433, 439, 443} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block13 : ∀ u : Fin 64,
    (832 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 19, 53, 107, 109, 211, 419, 421, 431, 433, 439, 443} : Finset ℕ), ¬ r ∣ 31 * (832 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (832 + (u : ℕ)) →
    832 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block14 : ({3, 5, 7, 11, 29, 59, 113, 227, 229, 233, 239, 449, 457, 461, 463, 467, 479} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block14 : ∀ u : Fin 64,
    (896 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 29, 59, 113, 227, 229, 233, 239, 449, 457, 461, 463, 467, 479} : Finset ℕ), ¬ r ∣ 31 * (896 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (896 + (u : ℕ)) →
    896 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block15 : ({3, 5, 7, 11, 13, 17, 61, 127, 241, 251, 487, 491, 499, 503, 509} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block15 : ∀ u : Fin 64,
    (960 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 61, 127, 241, 251, 487, 491, 499, 503, 509} : Finset ℕ), ¬ r ∣ 31 * (960 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (960 + (u : ℕ)) →
    960 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block16 : ({3, 5, 7, 11, 13, 23, 67, 131, 263, 269, 271, 521, 523, 541} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block16 : ∀ u : Fin 64,
    (1024 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 23, 67, 131, 263, 269, 271, 521, 523, 541} : Finset ℕ), ¬ r ∣ 31 * (1024 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (1024 + (u : ℕ)) →
    1024 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block17 : ({3, 5, 7, 11, 13, 17, 19, 71, 137, 139, 277, 281, 283, 547, 557, 563, 569, 571} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block17 : ∀ u : Fin 64,
    (1088 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 71, 137, 139, 277, 281, 283, 547, 557, 563, 569, 571} : Finset ℕ), ¬ r ∣ 31 * (1088 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (1088 + (u : ℕ)) →
    1088 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block18 : ({3, 5, 7, 11, 13, 17, 37, 73, 149, 151, 293, 577, 587, 593, 599, 601} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block18 : ∀ u : Fin 64,
    (1152 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 37, 73, 149, 151, 293, 577, 587, 593, 599, 601} : Finset ℕ), ¬ r ∣ 31 * (1152 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (1152 + (u : ℕ)) →
    1152 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block19 : ({3, 5, 7, 11, 13, 17, 19, 79, 157, 307, 311, 313, 317, 613, 617, 619, 631} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block19 : ∀ u : Fin 64,
    (1216 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 79, 157, 307, 311, 313, 317, 613, 617, 619, 631} : Finset ℕ), ¬ r ∣ 31 * (1216 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (1216 + (u : ℕ)) →
    1216 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block20 : ({3, 5, 7, 11, 17, 23, 41, 83, 163, 167, 331, 641, 643, 647, 653, 659, 661} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block20 : ∀ u : Fin 64,
    (1280 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 17, 23, 41, 83, 163, 167, 331, 641, 643, 647, 653, 659, 661} : Finset ℕ), ¬ r ∣ 31 * (1280 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (1280 + (u : ℕ)) →
    1280 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block21 : ({3, 5, 7, 13, 17, 19, 43, 173, 337, 347, 349, 673, 677, 683, 691, 701} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block21 : ∀ u : Fin 64,
    (1344 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 13, 17, 19, 43, 173, 337, 347, 349, 673, 677, 683, 691, 701} : Finset ℕ), ¬ r ∣ 31 * (1344 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (1344 + (u : ℕ)) →
    1344 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block22 : ({3, 5, 7, 11, 17, 19, 89, 179, 181, 353, 359, 367, 709, 719, 727, 733} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block22 : ∀ u : Fin 64,
    (1408 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 17, 19, 89, 179, 181, 353, 359, 367, 709, 719, 727, 733} : Finset ℕ), ¬ r ∣ 31 * (1408 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (1408 + (u : ℕ)) →
    1408 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block23 : ({3, 5, 7, 11, 13, 23, 47, 191, 373, 379, 383, 739, 743, 751, 757, 761} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block23 : ∀ u : Fin 64,
    (1472 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 23, 47, 191, 373, 379, 383, 739, 743, 751, 757, 761} : Finset ℕ), ¬ r ∣ 31 * (1472 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (1472 + (u : ℕ)) →
    1472 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block24 : ({3, 5, 7, 11, 13, 17, 19, 97, 193, 197, 199, 389, 397, 769, 773, 787, 797} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block24 : ∀ u : Fin 64,
    (1536 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 97, 193, 197, 199, 389, 397, 769, 773, 787, 797} : Finset ℕ), ¬ r ∣ 31 * (1536 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (1536 + (u : ℕ)) →
    1536 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block25 : ({3, 5, 7, 11, 19, 101, 103, 401, 409, 809, 811, 821, 823, 827, 829} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block25 : ∀ u : Fin 64,
    (1600 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 19, 101, 103, 401, 409, 809, 811, 821, 823, 827, 829} : Finset ℕ), ¬ r ∣ 31 * (1600 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (1600 + (u : ℕ)) →
    1600 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block26 : ({3, 5, 7, 11, 13, 23, 29, 53, 107, 211, 419, 421, 431, 839, 853, 857, 859, 863} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block26 : ∀ u : Fin 64,
    (1664 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 23, 29, 53, 107, 211, 419, 421, 431, 839, 853, 857, 859, 863} : Finset ℕ), ¬ r ∣ 31 * (1664 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (1664 + (u : ℕ)) →
    1664 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

private lemma guard31_block27 : ({3, 5, 11, 13, 19, 109, 433, 439, 877, 881} : Finset ℕ) ⊆ avoid31 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31_block27 : ∀ u : Fin 38,
    (1728 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 11, 13, 19, 109, 433, 439, 877, 881} : Finset ℕ), ¬ r ∣ 31 * (1728 + (u : ℕ))) →
    ¬ 31 * 31 ∣ 31 * (1728 + (u : ℕ)) →
    1728 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify31 : ∀ t : Fin 1766, (t : ℕ) % 2 = 0 →
    (∀ r ∈ avoid31, ¬ r ∣ 31 * (t : ℕ)) →
    ¬ 31 * 31 ∣ 31 * (t : ℕ) →
    (t : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028, 1214} : Finset ℕ) := by
  intro t heven ha hs
  by_cases h0 : (t : ℕ) < 64
  · have hu : (t : ℕ) - 0 < 64 := by omega
    have heq : 0 + ((t : ℕ) - 0) = (t : ℕ) := by omega
    have h := classify31_block0 ⟨(t : ℕ) - 0, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block0 hr)) hs
  by_cases h1 : (t : ℕ) < 128
  · have hu : (t : ℕ) - 64 < 64 := by omega
    have heq : 64 + ((t : ℕ) - 64) = (t : ℕ) := by omega
    have h := classify31_block1 ⟨(t : ℕ) - 64, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block1 hr)) hs
  by_cases h2 : (t : ℕ) < 192
  · have hu : (t : ℕ) - 128 < 64 := by omega
    have heq : 128 + ((t : ℕ) - 128) = (t : ℕ) := by omega
    have h := classify31_block2 ⟨(t : ℕ) - 128, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block2 hr)) hs
  by_cases h3 : (t : ℕ) < 256
  · have hu : (t : ℕ) - 192 < 64 := by omega
    have heq : 192 + ((t : ℕ) - 192) = (t : ℕ) := by omega
    have h := classify31_block3 ⟨(t : ℕ) - 192, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block3 hr)) hs
  by_cases h4 : (t : ℕ) < 320
  · have hu : (t : ℕ) - 256 < 64 := by omega
    have heq : 256 + ((t : ℕ) - 256) = (t : ℕ) := by omega
    have h := classify31_block4 ⟨(t : ℕ) - 256, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block4 hr)) hs
  by_cases h5 : (t : ℕ) < 384
  · have hu : (t : ℕ) - 320 < 64 := by omega
    have heq : 320 + ((t : ℕ) - 320) = (t : ℕ) := by omega
    have h := classify31_block5 ⟨(t : ℕ) - 320, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block5 hr)) hs
  by_cases h6 : (t : ℕ) < 448
  · have hu : (t : ℕ) - 384 < 64 := by omega
    have heq : 384 + ((t : ℕ) - 384) = (t : ℕ) := by omega
    have h := classify31_block6 ⟨(t : ℕ) - 384, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block6 hr)) hs
  by_cases h7 : (t : ℕ) < 512
  · have hu : (t : ℕ) - 448 < 64 := by omega
    have heq : 448 + ((t : ℕ) - 448) = (t : ℕ) := by omega
    have h := classify31_block7 ⟨(t : ℕ) - 448, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block7 hr)) hs
  by_cases h8 : (t : ℕ) < 576
  · have hu : (t : ℕ) - 512 < 64 := by omega
    have heq : 512 + ((t : ℕ) - 512) = (t : ℕ) := by omega
    have h := classify31_block8 ⟨(t : ℕ) - 512, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block8 hr)) hs
  by_cases h9 : (t : ℕ) < 640
  · have hu : (t : ℕ) - 576 < 64 := by omega
    have heq : 576 + ((t : ℕ) - 576) = (t : ℕ) := by omega
    have h := classify31_block9 ⟨(t : ℕ) - 576, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block9 hr)) hs
  by_cases h10 : (t : ℕ) < 704
  · have hu : (t : ℕ) - 640 < 64 := by omega
    have heq : 640 + ((t : ℕ) - 640) = (t : ℕ) := by omega
    have h := classify31_block10 ⟨(t : ℕ) - 640, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block10 hr)) hs
  by_cases h11 : (t : ℕ) < 768
  · have hu : (t : ℕ) - 704 < 64 := by omega
    have heq : 704 + ((t : ℕ) - 704) = (t : ℕ) := by omega
    have h := classify31_block11 ⟨(t : ℕ) - 704, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block11 hr)) hs
  by_cases h12 : (t : ℕ) < 832
  · have hu : (t : ℕ) - 768 < 64 := by omega
    have heq : 768 + ((t : ℕ) - 768) = (t : ℕ) := by omega
    have h := classify31_block12 ⟨(t : ℕ) - 768, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block12 hr)) hs
  by_cases h13 : (t : ℕ) < 896
  · have hu : (t : ℕ) - 832 < 64 := by omega
    have heq : 832 + ((t : ℕ) - 832) = (t : ℕ) := by omega
    have h := classify31_block13 ⟨(t : ℕ) - 832, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block13 hr)) hs
  by_cases h14 : (t : ℕ) < 960
  · have hu : (t : ℕ) - 896 < 64 := by omega
    have heq : 896 + ((t : ℕ) - 896) = (t : ℕ) := by omega
    have h := classify31_block14 ⟨(t : ℕ) - 896, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block14 hr)) hs
  by_cases h15 : (t : ℕ) < 1024
  · have hu : (t : ℕ) - 960 < 64 := by omega
    have heq : 960 + ((t : ℕ) - 960) = (t : ℕ) := by omega
    have h := classify31_block15 ⟨(t : ℕ) - 960, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block15 hr)) hs
  by_cases h16 : (t : ℕ) < 1088
  · have hu : (t : ℕ) - 1024 < 64 := by omega
    have heq : 1024 + ((t : ℕ) - 1024) = (t : ℕ) := by omega
    have h := classify31_block16 ⟨(t : ℕ) - 1024, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block16 hr)) hs
  by_cases h17 : (t : ℕ) < 1152
  · have hu : (t : ℕ) - 1088 < 64 := by omega
    have heq : 1088 + ((t : ℕ) - 1088) = (t : ℕ) := by omega
    have h := classify31_block17 ⟨(t : ℕ) - 1088, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block17 hr)) hs
  by_cases h18 : (t : ℕ) < 1216
  · have hu : (t : ℕ) - 1152 < 64 := by omega
    have heq : 1152 + ((t : ℕ) - 1152) = (t : ℕ) := by omega
    have h := classify31_block18 ⟨(t : ℕ) - 1152, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block18 hr)) hs
  by_cases h19 : (t : ℕ) < 1280
  · have hu : (t : ℕ) - 1216 < 64 := by omega
    have heq : 1216 + ((t : ℕ) - 1216) = (t : ℕ) := by omega
    have h := classify31_block19 ⟨(t : ℕ) - 1216, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block19 hr)) hs
  by_cases h20 : (t : ℕ) < 1344
  · have hu : (t : ℕ) - 1280 < 64 := by omega
    have heq : 1280 + ((t : ℕ) - 1280) = (t : ℕ) := by omega
    have h := classify31_block20 ⟨(t : ℕ) - 1280, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block20 hr)) hs
  by_cases h21 : (t : ℕ) < 1408
  · have hu : (t : ℕ) - 1344 < 64 := by omega
    have heq : 1344 + ((t : ℕ) - 1344) = (t : ℕ) := by omega
    have h := classify31_block21 ⟨(t : ℕ) - 1344, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block21 hr)) hs
  by_cases h22 : (t : ℕ) < 1472
  · have hu : (t : ℕ) - 1408 < 64 := by omega
    have heq : 1408 + ((t : ℕ) - 1408) = (t : ℕ) := by omega
    have h := classify31_block22 ⟨(t : ℕ) - 1408, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block22 hr)) hs
  by_cases h23 : (t : ℕ) < 1536
  · have hu : (t : ℕ) - 1472 < 64 := by omega
    have heq : 1472 + ((t : ℕ) - 1472) = (t : ℕ) := by omega
    have h := classify31_block23 ⟨(t : ℕ) - 1472, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block23 hr)) hs
  by_cases h24 : (t : ℕ) < 1600
  · have hu : (t : ℕ) - 1536 < 64 := by omega
    have heq : 1536 + ((t : ℕ) - 1536) = (t : ℕ) := by omega
    have h := classify31_block24 ⟨(t : ℕ) - 1536, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block24 hr)) hs
  by_cases h25 : (t : ℕ) < 1664
  · have hu : (t : ℕ) - 1600 < 64 := by omega
    have heq : 1600 + ((t : ℕ) - 1600) = (t : ℕ) := by omega
    have h := classify31_block25 ⟨(t : ℕ) - 1600, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block25 hr)) hs
  by_cases h26 : (t : ℕ) < 1728
  · have hu : (t : ℕ) - 1664 < 64 := by omega
    have heq : 1664 + ((t : ℕ) - 1664) = (t : ℕ) := by omega
    have h := classify31_block26 ⟨(t : ℕ) - 1664, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard31_block26 hr)) hs
  have hu : (t : ℕ) - 1728 < 38 := by omega
  have heq : 1728 + ((t : ℕ) - 1728) = (t : ℕ) := by omega
  have h := classify31_block27 ⟨(t : ℕ) - 1728, hu⟩
  rw [heq] at h
  exact h heven (fun r hr => ha r (guard31_block27 hr)) hs

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma table31 : ∀ t : Fin 1766,
    (∀ r ∈ avoid31, ¬ r ∣ 31 * (t : ℕ)) →
    ¬ 31 * 31 ∣ 31 * (t : ℕ) →
    (31 * (t : ℕ) - 1).Prime →
    31 * (t : ℕ) - 1 ∈ ({61, 991, 3967, 37633} : Finset ℕ) := by
  intro t ha hs hp
  have heven : (t : ℕ) % 2 = 0 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have ht := classify31 t heven ha hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht
  all_goals norm_num [ht] at hp
  all_goals norm_num [ht]

def avoid607 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma avoid607_spec : ∀ r ∈ avoid607, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r < 607 := by
  simp only [avoid607, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  norm_num [core607]

private lemma guard607_block0 : ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) ⊆ avoid607 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify607_block0 : ∀ u : Fin 64,
    (0 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), ¬ r ∣ 607 * (0 + (u : ℕ))) →
    ¬ 607 * 607 ∣ 607 * (0 + (u : ℕ)) →
    0 + (u : ℕ) ∈ ({2, 4, 8, 16, 32} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify607 : ∀ t : Fin 64, (t : ℕ) % 2 = 0 →
    (∀ r ∈ avoid607, ¬ r ∣ 607 * (t : ℕ)) →
    ¬ 607 * 607 ∣ 607 * (t : ℕ) →
    (t : ℕ) ∈ ({2, 4, 8, 16, 32} : Finset ℕ) := by
  intro t heven ha hs
  have hu : (t : ℕ) - 0 < 64 := by omega
  have heq : 0 + ((t : ℕ) - 0) = (t : ℕ) := by omega
  have h := classify607_block0 ⟨(t : ℕ) - 0, hu⟩
  rw [heq] at h
  exact h heven (fun r hr => ha r (guard607_block0 hr)) hs

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma table607 : ∀ t : Fin 64,
    (∀ r ∈ avoid607, ¬ r ∣ 607 * (t : ℕ)) →
    ¬ 607 * 607 ∣ 607 * (t : ℕ) →
    (607 * (t : ℕ) - 1).Prime →
    607 * (t : ℕ) - 1 ∈ ({1213, 19423} : Finset ℕ) := by
  intro t ha hs hp
  have heven : (t : ℕ) % 2 = 0 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have ht := classify607 t heven ha hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with ht | ht | ht | ht | ht
  all_goals norm_num [ht] at hp
  all_goals norm_num [ht]

def avoid19423 : Finset ℕ := {3}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma avoid19423_spec : ∀ r ∈ avoid19423, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r < 19423 := by
  simp only [avoid19423, Finset.mem_singleton, forall_eq]
  norm_num [core607]

private lemma guard19423_block0 : ({3} : Finset ℕ) ⊆ avoid19423 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify19423_block0 : ∀ u : Fin 8,
    (0 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3} : Finset ℕ), ¬ r ∣ 19423 * (0 + (u : ℕ))) →
    ¬ 19423 * 19423 ∣ 19423 * (0 + (u : ℕ)) →
    0 + (u : ℕ) ∈ ({2, 4} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify19423 : ∀ t : Fin 8, (t : ℕ) % 2 = 0 →
    (∀ r ∈ avoid19423, ¬ r ∣ 19423 * (t : ℕ)) →
    ¬ 19423 * 19423 ∣ 19423 * (t : ℕ) →
    (t : ℕ) ∈ ({2, 4} : Finset ℕ) := by
  intro t heven ha hs
  have hu : (t : ℕ) - 0 < 8 := by omega
  have heq : 0 + ((t : ℕ) - 0) = (t : ℕ) := by omega
  have h := classify19423_block0 ⟨(t : ℕ) - 0, hu⟩
  rw [heq] at h
  exact h heven (fun r hr => ha r (guard19423_block0 hr)) hs

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma table19423 : ∀ t : Fin 8,
    (∀ r ∈ avoid19423, ¬ r ∣ 19423 * (t : ℕ)) →
    ¬ 19423 * 19423 ∣ 19423 * (t : ℕ) →
    (19423 * (t : ℕ) - 1).Prime →
    19423 * (t : ℕ) - 1 ∈ (∅ : Finset ℕ) := by
  intro t ha hs hp
  have heven : (t : ℕ) % 2 = 0 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have ht := classify19423 t heven ha hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with ht | ht
  all_goals norm_num [ht] at hp

def avoid37633 : Finset ℕ := {3}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma avoid37633_spec : ∀ r ∈ avoid37633, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r < 37633 := by
  simp only [avoid37633, Finset.mem_singleton, forall_eq]
  norm_num [core607]

private lemma guard37633_block0 : (∅ : Finset ℕ) ⊆ avoid37633 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify37633_block0 : ∀ u : Fin 6,
    (0 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ (∅ : Finset ℕ), ¬ r ∣ 37633 * (0 + (u : ℕ))) →
    ¬ 37633 * 37633 ∣ 37633 * (0 + (u : ℕ)) →
    0 + (u : ℕ) ∈ ({2, 4} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify37633 : ∀ t : Fin 6, (t : ℕ) % 2 = 0 →
    (∀ r ∈ avoid37633, ¬ r ∣ 37633 * (t : ℕ)) →
    ¬ 37633 * 37633 ∣ 37633 * (t : ℕ) →
    (t : ℕ) ∈ ({2, 4} : Finset ℕ) := by
  intro t heven ha hs
  have hu : (t : ℕ) - 0 < 6 := by omega
  have heq : 0 + ((t : ℕ) - 0) = (t : ℕ) := by omega
  have h := classify37633_block0 ⟨(t : ℕ) - 0, hu⟩
  rw [heq] at h
  exact h heven (fun r hr => ha r (guard37633_block0 hr)) hs

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma table37633 : ∀ t : Fin 6,
    (∀ r ∈ avoid37633, ¬ r ∣ 37633 * (t : ℕ)) →
    ¬ 37633 * 37633 ∣ 37633 * (t : ℕ) →
    (37633 * (t : ℕ) - 1).Prime →
    37633 * (t : ℕ) - 1 ∈ (∅ : Finset ℕ) := by
  intro t ha hs hp
  have heven : (t : ℕ) % 2 = 0 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have ht := classify37633 t heven ha hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with ht | ht
  all_goals norm_num [ht] at hp

lemma low607 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h19 : 19 ∈ P)
    (h31 : 31 ∈ P) (h223 : 223 ∈ P) (h607 : 607 ∈ P) :
    ∀ p ∈ P, p ≤ 2222 → p ∈ core607 := by
  have hs : core607 ⊆ P := by
    intro p hp
    simp only [core607, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  exact low_from_core hP E hs (by decide) (by norm_num [core607])

lemma bound223 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hlow : ∀ r ∈ P, r ≤ 2222 → r ∈ core607) (hp : p ∈ P)
    (hd : 223 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 223 ≤ r) :
    65537 ≤ p := by
  obtain ⟨hclosed, _, hsq⟩ := facts257 hP E
  have ha : ∀ r ∈ avoid223, ¬ r ∣ p + 1 := avoid_from_support (U := ∅)
    (fun r hr hr2 hr257 hdr => hclosed r hr hr2 hr257 p hp hdr)
    hlow hmin (by simp) avoid223_spec
  have hs := hsq 223 (by norm_num) (by decide) (by decide) p hp
  rcases successor_cases (c := 223) (K := 294) (S := avoid223) (U := {1783})
      (hP p hp).1 hd ha hs (fun t ht ha hs => table223 t ha hs ht) with h | h
  · have heq : p = 1783 := by simpa using h
    subst p
    have hf := hlow 1783 hp (by decide)
    norm_num [core607] at hf
  · omega

lemma bound31 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hlow : ∀ r ∈ P, r ≤ 2222 → r ∈ core607) (h3967 : 3967 ∉ P) (hp : p ∈ P)
    (hd : 31 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 31 ≤ r) :
    p = 37633 ∨ 54745 ≤ p := by
  obtain ⟨hclosed, _, hsq⟩ := facts257 hP E
  have ha : ∀ r ∈ avoid31, ¬ r ∣ p + 1 := avoid_from_support (U := ∅)
    (fun r hr hr2 hr257 hdr => hclosed r hr hr2 hr257 p hp hdr)
    hlow hmin (by simp) avoid31_spec
  have hs := hsq 31 (by norm_num) (by decide) (by decide) p hp
  rcases successor_cases (c := 31) (K := 1766) (S := avoid31)
      (U := {61, 991, 3967, 37633}) (hP p hp).1 hd ha hs
      (fun t ht ha hs => table31 t ha hs ht) with h | h
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · have hf := hlow 61 hp (by decide)
      norm_num [core607] at hf
    · have hf := hlow 991 hp (by decide)
      norm_num [core607] at hf
    · exact (h3967 hp).elim
    · exact Or.inl rfl
  · exact Or.inr h

lemma bound607 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hlow : ∀ r ∈ P, r ≤ 2222 → r ∈ core607) (hp : p ∈ P)
    (hd : 607 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 607 ≤ r) :
    p = 19423 ∨ 38847 ≤ p := by
  have ha : ∀ r ∈ avoid607, ¬ r ∣ p + 1 := min_avoids hmin avoid607_spec
  have hs := (facts257 hP E).2.2 607 (by norm_num) (by decide) (by decide) p hp
  rcases successor_cases (c := 607) (K := 64) (S := avoid607) (U := {1213, 19423})
      (hP p hp).1 hd ha hs (fun t ht ha hs => table607 t ha hs ht) with h | h
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · have hf := hlow 1213 hp (by decide)
      norm_num [core607] at hf
    · exact Or.inl rfl
  · exact Or.inr h

lemma bound19423 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hp : p ∈ P) (hd : 19423 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 19423 ≤ r) :
    155383 ≤ p := by
  have ha : ∀ r ∈ avoid19423, ¬ r ∣ p + 1 := min_avoids hmin avoid19423_spec
  have hs := (facts257 hP E).2.2 19423 (by norm_num) (by decide) (by decide) p hp
  rcases successor_cases (c := 19423) (K := 8) (S := avoid19423) (U := ∅)
      (hP p hp).1 hd ha hs (fun t ht ha hs => table19423 t ha hs ht) with h | h
  · exact (Finset.notMem_empty p h).elim
  · omega

lemma bound37633 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hp : p ∈ P) (hd : 37633 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 37633 ≤ r) :
    200001 ≤ p := by
  have ha : ∀ r ∈ avoid37633, ¬ r ∣ p + 1 := min_avoids hmin avoid37633_spec
  have hs := (facts257 hP E).2.2 37633 (by norm_num) (by decide) (by decide) p hp
  rcases successor_cases (c := 37633) (K := 6) (S := avoid37633) (U := ∅)
      (hP p hp).1 hd ha hs (fun t ht ha hs => table37633 t ha hs ht) with h | h
  · exact (Finset.notMem_empty p h).elim
  · omega

def weight607 (p : ℕ) : ℚ :=
  if p = 3 then (4/3)*((6/5)*((20/19)*((608/607)*((19424/19423)*(155384/155382))))) else
  if p = 5 then (6/5)*((20/19)*((608/607)*((19424/19423)*(155384/155382)))) else
  if p = 7 then (8/7)*((224/223)*(65538/65536)) else
  if p = 19 then (20/19)*((608/607)*((19424/19423)*(155384/155382))) else
  if p = 31 then (32/31)*((37634/37633)*(200002/200000)) else
  if p = 127 then 1 else
  if p = 223 then (224/223)*(65538/65536) else
  if p = 607 then (608/607)*((19424/19423)*(155384/155382)) else
  if p = 4111 then 1 else
  if p = 8191 then (8192/8191)*((16382/16381)*(200002/200000)) else
  if p = 16381 then (16382/16381)*(200002/200000) else
  if p = 16447 then (16448/16447)*(200002/200000) else
  if p = 19423 then (19424/19423)*(155384/155382) else
  if p = 37633 then (37634/37633)*(200002/200000) else
  ((p : ℚ) + 1) / ((p : ℚ) - 1)

lemma weight607_bounds {p : ℕ} (hp : 2 ≤ p) (h127 : p ≠ 127) (h4111 : p ≠ 4111) :
    1 + 1 / (p : ℚ) ≤ weight607 p ∧
      weight607 p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p
    norm_num [weight607]
  by_cases h5 : p = 5
  · subst p
    norm_num [weight607]
  by_cases h7 : p = 7
  · subst p
    norm_num [weight607]
  by_cases h19 : p = 19
  · subst p
    norm_num [weight607]
  by_cases h31 : p = 31
  · subst p
    norm_num [weight607]
  by_cases h223 : p = 223
  · subst p
    norm_num [weight607]
  by_cases h607 : p = 607
  · subst p
    norm_num [weight607]
  by_cases h8191 : p = 8191
  · subst p
    norm_num [weight607]
  by_cases h16381 : p = 16381
  · subst p
    norm_num [weight607]
  by_cases h16447 : p = 16447
  · subst p
    norm_num [weight607]
  by_cases h19423 : p = 19423
  · subst p
    norm_num [weight607]
  by_cases h37633 : p = 37633
  · subst p
    norm_num [weight607]
  simp only [weight607, if_neg h3, if_neg h5, if_neg h7, if_neg h19, if_neg h31, if_neg h127, if_neg h223, if_neg h607, if_neg h4111, if_neg h8191, if_neg h16381, if_neg h16447, if_neg h19423, if_neg h37633]
  exact ⟨one_add_le_B hp, le_rfl⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem force607 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 64 ≤ m) (he : 32 ≤ e)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h19 : 19 ∈ P)
    (h31 : 31 ∈ P) (h223 : 223 ∈ P) (h607 : 607 ∈ P)
    (h3967 : 3967 ∉ P) (h4111 : 4111 ∉ P) : False := by
  have hlow := low607 hP E h3 h5 h7 h19 h31 h223 h607
  have h127 : 127 ∉ P := by
    intro hp
    have hf := hlow 127 hp (by decide)
    norm_num [core607] at hf
  obtain ⟨_, huniq, hsq⟩ := facts257 hP E
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight607 p ∧
      weight607 p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight607_bounds (hP p hp).1.two_le
      (fun h => h127 (h ▸ hp)) (fun h => h4111 (h ▸ hp))
  apply close257_tight hP E (by omega) he weight607 hBd
  · intro p hp c hc hd hmin hspec
    have hb := (hBd p hp).2
    have hmin' : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → c ≤ r :=
      fun r hr hr2 hr257 hdr => hmin r hr hr2 (by simpa using hr257) hdr
    by_cases hc3 : c = 3
    · subst c
      have howner : p = 5 := huniq 3 (by norm_num) (by decide) (by decide)
        p hp 5 h5 hd (by norm_num)
      subst p
      norm_num [weight607]
    by_cases hc5 : c = 5
    · subst c
      have howner : p = 19 := huniq 5 (by norm_num) (by decide) (by decide)
        p hp 19 h19 hd (by norm_num)
      subst p
      norm_num [weight607]
    by_cases hc7 : c = 7
    · subst c
      have howner : p = 223 := huniq 7 (by norm_num) (by decide) (by decide)
        p hp 223 h223 hd (by norm_num)
      subst p
      norm_num [weight607]
    by_cases hc19 : c = 19
    · subst c
      have howner : p = 607 := huniq 19 (by norm_num) (by decide) (by decide)
        p hp 607 h607 hd (by norm_num)
      subst p
      norm_num [weight607]
    by_cases hc223 : c = 223
    · subst c
      have hfar := hb.trans (B_anti (by decide : 2 ≤ 65537) (bound223 hP E hlow hp hd hmin'))
      exact (mul_le_mul_of_nonneg_left hfar
        (by positivity : (0 : ℚ) ≤ 1 + 1 / (223 : ℚ))).trans (by norm_num [weight607])
    by_cases hc19423 : c = 19423
    · subst c
      have hfar := hb.trans (B_anti (by decide : 2 ≤ 155383) (bound19423 hP E hp hd hmin'))
      exact (mul_le_mul_of_nonneg_left hfar
        (by positivity : (0 : ℚ) ≤ 1 + 1 / (19423 : ℚ))).trans (by norm_num [weight607])
    by_cases hc37633 : c = 37633
    · subst c
      have hfar := hb.trans (B_anti (by decide : 2 ≤ 200001) (bound37633 hP E hp hd hmin'))
      exact (mul_le_mul_of_nonneg_left hfar
        (by positivity : (0 : ℚ) ≤ 1 + 1 / (37633 : ℚ))).trans (by norm_num [weight607])
    by_cases hc16381 : c = 16381
    · subst c
      have hfar := hb.trans (B_anti (by decide : 2 ≤ 200001) (successor16381_ge200001 (hP p hp).1 hd hmin' (hsq 16381 (by norm_num) (by decide) (by decide) p hp)))
      exact (mul_le_mul_of_nonneg_left hfar
        (by positivity : (0 : ℚ) ≤ 1 + 1 / (16381 : ℚ))).trans (by norm_num [weight607])
    by_cases hc16447 : c = 16447
    · subst c
      have hfar := hb.trans (B_anti (by decide : 2 ≤ 200001) (successor16447_ge200001 (hP p hp).1 hd hmin' (hsq 16447 (by norm_num) (by decide) (by decide) p hp)))
      exact (mul_le_mul_of_nonneg_left hfar
        (by positivity : (0 : ℚ) ≤ 1 + 1 / (16447 : ℚ))).trans (by norm_num [weight607])
    by_cases hc31 : c = 31
    · subst c
      rcases bound31 hP E hlow h3967 hp hd hmin' with rfl | hge
      · norm_num [weight607]
      · have hfar := hb.trans (B_anti (by decide : 2 ≤ 54745) hge)
        exact (mul_le_mul_of_nonneg_left hfar
          (by positivity : (0 : ℚ) ≤ 1 + 1 / (31 : ℚ))).trans (by norm_num [weight607])
    by_cases hc607 : c = 607
    · subst c
      rcases bound607 hP E hlow hp hd hmin' with rfl | hge
      · norm_num [weight607]
      · have hfar := hb.trans (B_anti (by decide : 2 ≤ 38847) hge)
        exact (mul_le_mul_of_nonneg_left hfar
          (by positivity : (0 : ℚ) ≤ 1 + 1 / (607 : ℚ))).trans (by norm_num [weight607])
    by_cases hc8191 : c = 8191
    · subst c
      rcases successor8191_cases (hP p hp).1 hd hmin' (hsq 8191 (by norm_num) (by decide) (by decide) p hp) with rfl | hge
      · norm_num [weight607]
      · have hfar := hb.trans (B_anti (by decide : 2 ≤ 32763) hge)
        exact (mul_le_mul_of_nonneg_left hfar
          (by positivity : (0 : ℚ) ≤ 1 + 1 / (8191 : ℚ))).trans (by norm_num [weight607])
    by_cases hc127 : c = 127
    · exact (h127 (hc127 ▸ hc)).elim
    by_cases hc4111 : c = 4111
    · exact (h4111 (hc4111 ▸ hc)).elim
    exact (hspec (by simp [weight607, hc3, hc5, hc7, hc19, hc31, hc127, hc223, hc607, hc4111, hc8191, hc16381, hc16447, hc19423, hc37633])).elim
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight607]
  · norm_num [weight607]

end OMA.Rob257Support


/-
Further forced support in the 991 family. This component uses the generic
Common, LargeSuccessors, Tails and Finish components in OMA.Rob257H1, assembled
before it. It does not import any H1 final proof. The supplier-path method
comes from @adammcarter, @aroth01 and @jacklarmer; @wtho704 established the
forced core that motivates these two refinements.
-/
namespace OMA.Rob257Support
open OMA.Rob257H1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open scoped BigOperators

def core991 : Finset ℕ := {3, 5, 7, 19, 31, 223, 991}

def avoid991_19 : Finset ℕ := {3, 5, 7, 11, 13, 17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 227, 229, 233, 239, 241, 251, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma avoid991_19_spec : ∀ r ∈ avoid991_19, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r ≤ 919 ∧ (r < 19 ∨ r ∉ core991 ∨ r ∈ ({31} : Finset ℕ)) := by
  simp only [avoid991_19, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  norm_num [core991]

private lemma guard991_19_block0 : ({3, 5, 7, 11, 13, 17, 23, 29, 31} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block0 : ∀ u : Fin 64,
    (0 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 23, 29, 31} : Finset ℕ), ¬ r ∣ 19 * (0 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (0 + (u : ℕ)) →
    0 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block1 : ({3, 5, 7, 11, 13, 17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block1 : ∀ u : Fin 64,
    (64 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ), ¬ r ∣ 19 * (64 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (64 + (u : ℕ)) →
    64 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block2 : ({3, 5, 7, 11, 17, 23, 37, 41, 43, 47, 67, 71, 73, 79, 83, 89} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block2 : ∀ u : Fin 64,
    (128 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 17, 23, 37, 41, 43, 47, 67, 71, 73, 79, 83, 89} : Finset ℕ), ¬ r ∣ 19 * (128 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (128 + (u : ℕ)) →
    128 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block3 : ({3, 5, 7, 11, 13, 29, 31, 53, 59, 61, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block3 : ∀ u : Fin 64,
    (192 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 29, 31, 53, 59, 61, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ), ¬ r ∣ 19 * (192 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (192 + (u : ℕ)) →
    192 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block4 : ({3, 5, 7, 11, 17, 37, 67, 71, 73, 79, 131, 137, 139, 149, 151, 157} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block4 : ∀ u : Fin 64,
    (256 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 17, 37, 67, 71, 73, 79, 131, 137, 139, 149, 151, 157} : Finset ℕ), ¬ r ∣ 19 * (256 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (256 + (u : ℕ)) →
    256 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block5 : ({3, 5, 7, 11, 13, 23, 41, 43, 47, 83, 89, 163, 167, 173, 179, 181, 191} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block5 : ∀ u : Fin 64,
    (320 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 23, 41, 43, 47, 83, 89, 163, 167, 173, 179, 181, 191} : Finset ℕ), ¬ r ∣ 19 * (320 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (320 + (u : ℕ)) →
    320 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block6 : ({3, 5, 7, 13, 53, 97, 101, 103, 107, 109, 193, 197, 199, 211} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block6 : ∀ u : Fin 64,
    (384 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 13, 53, 97, 101, 103, 107, 109, 193, 197, 199, 211} : Finset ℕ), ¬ r ∣ 19 * (384 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (384 + (u : ℕ)) →
    384 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block7 : ({3, 5, 7, 11, 29, 31, 59, 61, 113, 127, 227, 229, 233, 239, 241, 251} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block7 : ∀ u : Fin 64,
    (448 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 29, 31, 59, 61, 113, 127, 227, 229, 233, 239, 241, 251} : Finset ℕ), ¬ r ∣ 19 * (448 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (448 + (u : ℕ)) →
    448 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block8 : ({3, 5, 7, 11, 17, 67, 71, 131, 137, 139, 263, 269, 271, 277, 281, 283} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block8 : ∀ u : Fin 64,
    (512 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 17, 67, 71, 131, 137, 139, 263, 269, 271, 277, 281, 283} : Finset ℕ), ¬ r ∣ 19 * (512 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (512 + (u : ℕ)) →
    512 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block9 : ({3, 5, 7, 11, 13, 17, 37, 73, 79, 149, 151, 157, 293, 307, 311, 313, 317} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block9 : ∀ u : Fin 64,
    (576 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 37, 73, 79, 149, 151, 157, 293, 307, 311, 313, 317} : Finset ℕ), ¬ r ∣ 19 * (576 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (576 + (u : ℕ)) →
    576 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block10 : ({3, 5, 7, 11, 13, 41, 43, 83, 163, 167, 173, 331, 337, 347, 349} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block10 : ∀ u : Fin 64,
    (640 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 41, 43, 83, 163, 167, 173, 331, 337, 347, 349} : Finset ℕ), ¬ r ∣ 19 * (640 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (640 + (u : ℕ)) →
    640 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block11 : ({3, 5, 7, 11, 13, 23, 47, 89, 179, 181, 191, 353, 359, 367, 373, 379, 383} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block11 : ∀ u : Fin 64,
    (704 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 23, 47, 89, 179, 181, 191, 353, 359, 367, 373, 379, 383} : Finset ℕ), ¬ r ∣ 19 * (704 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (704 + (u : ℕ)) →
    704 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block12 : ({3, 5, 7, 11, 13, 17, 97, 101, 103, 193, 197, 199, 389, 397, 401, 409} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block12 : ∀ u : Fin 64,
    (768 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 97, 101, 103, 193, 197, 199, 389, 397, 401, 409} : Finset ℕ), ¬ r ∣ 19 * (768 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (768 + (u : ℕ)) →
    768 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block13 : ({3, 5, 7, 13, 53, 107, 109, 211, 419, 421, 431, 433, 439, 443} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block13 : ∀ u : Fin 64,
    (832 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 13, 53, 107, 109, 211, 419, 421, 431, 433, 439, 443} : Finset ℕ), ¬ r ∣ 19 * (832 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (832 + (u : ℕ)) →
    832 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block14 : ({3, 5, 7, 11, 29, 59, 113, 227, 229, 233, 239, 449, 457, 461, 463, 467, 479} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block14 : ∀ u : Fin 64,
    (896 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 29, 59, 113, 227, 229, 233, 239, 449, 457, 461, 463, 467, 479} : Finset ℕ), ¬ r ∣ 19 * (896 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (896 + (u : ℕ)) →
    896 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block15 : ({3, 5, 7, 11, 13, 17, 31, 61, 127, 241, 251, 487, 491, 499, 503, 509} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block15 : ∀ u : Fin 64,
    (960 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 31, 61, 127, 241, 251, 487, 491, 499, 503, 509} : Finset ℕ), ¬ r ∣ 19 * (960 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (960 + (u : ℕ)) →
    960 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block16 : ({3, 5, 7, 11, 13, 17, 23, 67, 131, 263, 269, 271, 521, 523, 541} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block16 : ∀ u : Fin 64,
    (1024 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 23, 67, 131, 263, 269, 271, 521, 523, 541} : Finset ℕ), ¬ r ∣ 19 * (1024 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (1024 + (u : ℕ)) →
    1024 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block17 : ({3, 5, 7, 11, 13, 17, 71, 137, 139, 277, 281, 283, 547, 557, 563, 569, 571} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block17 : ∀ u : Fin 64,
    (1088 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 71, 137, 139, 277, 281, 283, 547, 557, 563, 569, 571} : Finset ℕ), ¬ r ∣ 19 * (1088 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (1088 + (u : ℕ)) →
    1088 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block18 : ({3, 5, 7, 11, 13, 17, 37, 73, 149, 151, 293, 577, 587, 593, 599, 601, 607} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block18 : ∀ u : Fin 64,
    (1152 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 37, 73, 149, 151, 293, 577, 587, 593, 599, 601, 607} : Finset ℕ), ¬ r ∣ 19 * (1152 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (1152 + (u : ℕ)) →
    1152 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block19 : ({3, 5, 7, 11, 13, 17, 79, 157, 307, 311, 313, 317, 613, 617, 619, 631} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block19 : ∀ u : Fin 64,
    (1216 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 79, 157, 307, 311, 313, 317, 613, 617, 619, 631} : Finset ℕ), ¬ r ∣ 19 * (1216 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (1216 + (u : ℕ)) →
    1216 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block20 : ({3, 5, 7, 11, 23, 41, 83, 163, 167, 331, 641, 643, 647, 653, 659, 661} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block20 : ∀ u : Fin 64,
    (1280 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 23, 41, 83, 163, 167, 331, 641, 643, 647, 653, 659, 661} : Finset ℕ), ¬ r ∣ 19 * (1280 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (1280 + (u : ℕ)) →
    1280 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block21 : ({3, 5, 7, 11, 13, 17, 43, 173, 337, 347, 349, 673, 677, 683, 691, 701} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block21 : ∀ u : Fin 64,
    (1344 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 43, 173, 337, 347, 349, 673, 677, 683, 691, 701} : Finset ℕ), ¬ r ∣ 19 * (1344 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (1344 + (u : ℕ)) →
    1344 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block22 : ({3, 5, 7, 11, 17, 23, 89, 179, 181, 353, 359, 367, 709, 719, 727, 733} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block22 : ∀ u : Fin 64,
    (1408 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 17, 23, 89, 179, 181, 353, 359, 367, 709, 719, 727, 733} : Finset ℕ), ¬ r ∣ 19 * (1408 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (1408 + (u : ℕ)) →
    1408 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block23 : ({3, 5, 7, 11, 13, 23, 47, 191, 373, 379, 383, 739, 743, 751, 757, 761} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block23 : ∀ u : Fin 64,
    (1472 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 23, 47, 191, 373, 379, 383, 739, 743, 751, 757, 761} : Finset ℕ), ¬ r ∣ 19 * (1472 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (1472 + (u : ℕ)) →
    1472 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block24 : ({3, 5, 7, 11, 13, 17, 97, 193, 197, 199, 389, 397, 769, 773, 787, 797} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block24 : ∀ u : Fin 64,
    (1536 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 97, 193, 197, 199, 389, 397, 769, 773, 787, 797} : Finset ℕ), ¬ r ∣ 19 * (1536 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (1536 + (u : ℕ)) →
    1536 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block25 : ({3, 5, 7, 11, 13, 101, 103, 401, 409, 809, 811, 821, 823, 827, 829} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block25 : ∀ u : Fin 64,
    (1600 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 101, 103, 401, 409, 809, 811, 821, 823, 827, 829} : Finset ℕ), ¬ r ∣ 19 * (1600 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (1600 + (u : ℕ)) →
    1600 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

private lemma guard991_19_block26 : ({3, 5, 7, 13, 23, 29, 53, 107, 211, 419, 421, 431, 839, 853, 857, 859} : Finset ℕ) ⊆ avoid991_19 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19_block26 : ∀ u : Fin 61,
    (1664 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 13, 23, 29, 53, 107, 211, 419, 421, 431, 839, 853, 857, 859} : Finset ℕ), ¬ r ∣ 19 * (1664 + (u : ℕ))) →
    ¬ 19 * 19 ∣ 19 * (1664 + (u : ℕ)) →
    1664 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19 : ∀ t : Fin 1725, (t : ℕ) % 2 = 0 →
    (∀ r ∈ avoid991_19, ¬ r ∣ 19 * (t : ℕ)) →
    ¬ 19 * 19 ∣ 19 * (t : ℕ) →
    (t : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 446, 512, 514, 892, 1024, 1028} : Finset ℕ) := by
  intro t heven ha hs
  by_cases h0 : (t : ℕ) < 64
  · have hu : (t : ℕ) - 0 < 64 := by omega
    have heq : 0 + ((t : ℕ) - 0) = (t : ℕ) := by omega
    have h := classify991_19_block0 ⟨(t : ℕ) - 0, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block0 hr)) hs
  by_cases h1 : (t : ℕ) < 128
  · have hu : (t : ℕ) - 64 < 64 := by omega
    have heq : 64 + ((t : ℕ) - 64) = (t : ℕ) := by omega
    have h := classify991_19_block1 ⟨(t : ℕ) - 64, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block1 hr)) hs
  by_cases h2 : (t : ℕ) < 192
  · have hu : (t : ℕ) - 128 < 64 := by omega
    have heq : 128 + ((t : ℕ) - 128) = (t : ℕ) := by omega
    have h := classify991_19_block2 ⟨(t : ℕ) - 128, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block2 hr)) hs
  by_cases h3 : (t : ℕ) < 256
  · have hu : (t : ℕ) - 192 < 64 := by omega
    have heq : 192 + ((t : ℕ) - 192) = (t : ℕ) := by omega
    have h := classify991_19_block3 ⟨(t : ℕ) - 192, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block3 hr)) hs
  by_cases h4 : (t : ℕ) < 320
  · have hu : (t : ℕ) - 256 < 64 := by omega
    have heq : 256 + ((t : ℕ) - 256) = (t : ℕ) := by omega
    have h := classify991_19_block4 ⟨(t : ℕ) - 256, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block4 hr)) hs
  by_cases h5 : (t : ℕ) < 384
  · have hu : (t : ℕ) - 320 < 64 := by omega
    have heq : 320 + ((t : ℕ) - 320) = (t : ℕ) := by omega
    have h := classify991_19_block5 ⟨(t : ℕ) - 320, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block5 hr)) hs
  by_cases h6 : (t : ℕ) < 448
  · have hu : (t : ℕ) - 384 < 64 := by omega
    have heq : 384 + ((t : ℕ) - 384) = (t : ℕ) := by omega
    have h := classify991_19_block6 ⟨(t : ℕ) - 384, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block6 hr)) hs
  by_cases h7 : (t : ℕ) < 512
  · have hu : (t : ℕ) - 448 < 64 := by omega
    have heq : 448 + ((t : ℕ) - 448) = (t : ℕ) := by omega
    have h := classify991_19_block7 ⟨(t : ℕ) - 448, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block7 hr)) hs
  by_cases h8 : (t : ℕ) < 576
  · have hu : (t : ℕ) - 512 < 64 := by omega
    have heq : 512 + ((t : ℕ) - 512) = (t : ℕ) := by omega
    have h := classify991_19_block8 ⟨(t : ℕ) - 512, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block8 hr)) hs
  by_cases h9 : (t : ℕ) < 640
  · have hu : (t : ℕ) - 576 < 64 := by omega
    have heq : 576 + ((t : ℕ) - 576) = (t : ℕ) := by omega
    have h := classify991_19_block9 ⟨(t : ℕ) - 576, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block9 hr)) hs
  by_cases h10 : (t : ℕ) < 704
  · have hu : (t : ℕ) - 640 < 64 := by omega
    have heq : 640 + ((t : ℕ) - 640) = (t : ℕ) := by omega
    have h := classify991_19_block10 ⟨(t : ℕ) - 640, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block10 hr)) hs
  by_cases h11 : (t : ℕ) < 768
  · have hu : (t : ℕ) - 704 < 64 := by omega
    have heq : 704 + ((t : ℕ) - 704) = (t : ℕ) := by omega
    have h := classify991_19_block11 ⟨(t : ℕ) - 704, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block11 hr)) hs
  by_cases h12 : (t : ℕ) < 832
  · have hu : (t : ℕ) - 768 < 64 := by omega
    have heq : 768 + ((t : ℕ) - 768) = (t : ℕ) := by omega
    have h := classify991_19_block12 ⟨(t : ℕ) - 768, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block12 hr)) hs
  by_cases h13 : (t : ℕ) < 896
  · have hu : (t : ℕ) - 832 < 64 := by omega
    have heq : 832 + ((t : ℕ) - 832) = (t : ℕ) := by omega
    have h := classify991_19_block13 ⟨(t : ℕ) - 832, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block13 hr)) hs
  by_cases h14 : (t : ℕ) < 960
  · have hu : (t : ℕ) - 896 < 64 := by omega
    have heq : 896 + ((t : ℕ) - 896) = (t : ℕ) := by omega
    have h := classify991_19_block14 ⟨(t : ℕ) - 896, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block14 hr)) hs
  by_cases h15 : (t : ℕ) < 1024
  · have hu : (t : ℕ) - 960 < 64 := by omega
    have heq : 960 + ((t : ℕ) - 960) = (t : ℕ) := by omega
    have h := classify991_19_block15 ⟨(t : ℕ) - 960, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block15 hr)) hs
  by_cases h16 : (t : ℕ) < 1088
  · have hu : (t : ℕ) - 1024 < 64 := by omega
    have heq : 1024 + ((t : ℕ) - 1024) = (t : ℕ) := by omega
    have h := classify991_19_block16 ⟨(t : ℕ) - 1024, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block16 hr)) hs
  by_cases h17 : (t : ℕ) < 1152
  · have hu : (t : ℕ) - 1088 < 64 := by omega
    have heq : 1088 + ((t : ℕ) - 1088) = (t : ℕ) := by omega
    have h := classify991_19_block17 ⟨(t : ℕ) - 1088, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block17 hr)) hs
  by_cases h18 : (t : ℕ) < 1216
  · have hu : (t : ℕ) - 1152 < 64 := by omega
    have heq : 1152 + ((t : ℕ) - 1152) = (t : ℕ) := by omega
    have h := classify991_19_block18 ⟨(t : ℕ) - 1152, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block18 hr)) hs
  by_cases h19 : (t : ℕ) < 1280
  · have hu : (t : ℕ) - 1216 < 64 := by omega
    have heq : 1216 + ((t : ℕ) - 1216) = (t : ℕ) := by omega
    have h := classify991_19_block19 ⟨(t : ℕ) - 1216, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block19 hr)) hs
  by_cases h20 : (t : ℕ) < 1344
  · have hu : (t : ℕ) - 1280 < 64 := by omega
    have heq : 1280 + ((t : ℕ) - 1280) = (t : ℕ) := by omega
    have h := classify991_19_block20 ⟨(t : ℕ) - 1280, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block20 hr)) hs
  by_cases h21 : (t : ℕ) < 1408
  · have hu : (t : ℕ) - 1344 < 64 := by omega
    have heq : 1344 + ((t : ℕ) - 1344) = (t : ℕ) := by omega
    have h := classify991_19_block21 ⟨(t : ℕ) - 1344, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block21 hr)) hs
  by_cases h22 : (t : ℕ) < 1472
  · have hu : (t : ℕ) - 1408 < 64 := by omega
    have heq : 1408 + ((t : ℕ) - 1408) = (t : ℕ) := by omega
    have h := classify991_19_block22 ⟨(t : ℕ) - 1408, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block22 hr)) hs
  by_cases h23 : (t : ℕ) < 1536
  · have hu : (t : ℕ) - 1472 < 64 := by omega
    have heq : 1472 + ((t : ℕ) - 1472) = (t : ℕ) := by omega
    have h := classify991_19_block23 ⟨(t : ℕ) - 1472, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block23 hr)) hs
  by_cases h24 : (t : ℕ) < 1600
  · have hu : (t : ℕ) - 1536 < 64 := by omega
    have heq : 1536 + ((t : ℕ) - 1536) = (t : ℕ) := by omega
    have h := classify991_19_block24 ⟨(t : ℕ) - 1536, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block24 hr)) hs
  by_cases h25 : (t : ℕ) < 1664
  · have hu : (t : ℕ) - 1600 < 64 := by omega
    have heq : 1600 + ((t : ℕ) - 1600) = (t : ℕ) := by omega
    have h := classify991_19_block25 ⟨(t : ℕ) - 1600, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_19_block25 hr)) hs
  have hu : (t : ℕ) - 1664 < 61 := by omega
  have heq : 1664 + ((t : ℕ) - 1664) = (t : ℕ) := by omega
  have h := classify991_19_block26 ⟨(t : ℕ) - 1664, hu⟩
  rw [heq] at h
  exact h heven (fun r hr => ha r (guard991_19_block26 hr)) hs

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma table991_19 : ∀ t : Fin 1725,
    (∀ r ∈ avoid991_19, ¬ r ∣ 19 * (t : ℕ)) →
    ¬ 19 * 19 ∣ 19 * (t : ℕ) →
    (19 * (t : ℕ) - 1).Prime →
    19 * (t : ℕ) - 1 ∈ ({37, 151, 607, 19531} : Finset ℕ) := by
  intro t ha hs hp
  have heven : (t : ℕ) % 2 = 0 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have ht := classify991_19 t heven ha hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht
  all_goals norm_num [ht] at hp
  all_goals norm_num [ht]

def avoid991_223 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 227, 229, 233, 239, 241, 251, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma avoid991_223_spec : ∀ r ∈ avoid991_223, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r ≤ 919 ∧ (r < 223 ∨ r ∉ core991 ∨ r ∈ (∅ : Finset ℕ)) := by
  simp only [avoid991_223, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  norm_num [core991]

private lemma guard991_223_block0 : ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) ⊆ avoid991_223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_223_block0 : ∀ u : Fin 64,
    (0 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), ¬ r ∣ 223 * (0 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (0 + (u : ℕ)) →
    0 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard991_223_block1 : ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ) ⊆ avoid991_223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_223_block1 : ∀ u : Fin 64,
    (64 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ), ¬ r ∣ 223 * (64 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (64 + (u : ℕ)) →
    64 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard991_223_block2 : ({3, 5, 7, 11, 17, 19, 23, 37, 41, 43, 47, 67, 71, 73, 79, 83, 89} : Finset ℕ) ⊆ avoid991_223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_223_block2 : ∀ u : Fin 64,
    (128 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 17, 19, 23, 37, 41, 43, 47, 67, 71, 73, 79, 83, 89} : Finset ℕ), ¬ r ∣ 223 * (128 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (128 + (u : ℕ)) →
    128 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard991_223_block3 : ({3, 5, 7, 11, 13, 29, 31, 53, 59, 61, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) ⊆ avoid991_223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_223_block3 : ∀ u : Fin 64,
    (192 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 29, 31, 53, 59, 61, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ), ¬ r ∣ 223 * (192 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (192 + (u : ℕ)) →
    192 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard991_223_block4 : ({3, 5, 7, 11, 17, 19, 37, 67, 71, 73, 79, 131, 137, 139, 149, 151, 157} : Finset ℕ) ⊆ avoid991_223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_223_block4 : ∀ u : Fin 64,
    (256 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 17, 19, 37, 67, 71, 73, 79, 131, 137, 139, 149, 151, 157} : Finset ℕ), ¬ r ∣ 223 * (256 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (256 + (u : ℕ)) →
    256 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard991_223_block5 : ({3, 5, 7, 11, 13, 23, 41, 43, 47, 83, 89, 163, 167, 173, 179, 181, 191} : Finset ℕ) ⊆ avoid991_223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_223_block5 : ∀ u : Fin 64,
    (320 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 23, 41, 43, 47, 83, 89, 163, 167, 173, 179, 181, 191} : Finset ℕ), ¬ r ∣ 223 * (320 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (320 + (u : ℕ)) →
    320 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard991_223_block6 : ({3, 5, 7, 11, 13, 53, 97, 101, 103, 107, 109, 193, 197, 199, 211} : Finset ℕ) ⊆ avoid991_223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_223_block6 : ∀ u : Fin 64,
    (384 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 53, 97, 101, 103, 107, 109, 193, 197, 199, 211} : Finset ℕ), ¬ r ∣ 223 * (384 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (384 + (u : ℕ)) →
    384 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard991_223_block7 : ({3, 5, 7, 11, 13, 29, 31, 59, 61, 113, 127, 227, 229, 233, 239, 241, 251} : Finset ℕ) ⊆ avoid991_223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_223_block7 : ∀ u : Fin 64,
    (448 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 29, 31, 59, 61, 113, 127, 227, 229, 233, 239, 241, 251} : Finset ℕ), ¬ r ∣ 223 * (448 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (448 + (u : ℕ)) →
    448 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard991_223_block8 : ({3, 5, 7, 11, 17, 67, 71, 131, 137, 139, 263, 269, 271, 277, 281, 283} : Finset ℕ) ⊆ avoid991_223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_223_block8 : ∀ u : Fin 64,
    (512 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 17, 67, 71, 131, 137, 139, 263, 269, 271, 277, 281, 283} : Finset ℕ), ¬ r ∣ 223 * (512 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (512 + (u : ℕ)) →
    512 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard991_223_block9 : ({3, 5, 7, 11, 13, 17, 19, 37, 73, 79, 149, 151, 157, 293, 307, 311, 313, 317} : Finset ℕ) ⊆ avoid991_223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_223_block9 : ∀ u : Fin 64,
    (576 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 37, 73, 79, 149, 151, 157, 293, 307, 311, 313, 317} : Finset ℕ), ¬ r ∣ 223 * (576 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (576 + (u : ℕ)) →
    576 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard991_223_block10 : ({3, 5, 7, 11, 13, 17, 41, 43, 83, 163, 167, 173, 331, 337, 347, 349} : Finset ℕ) ⊆ avoid991_223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_223_block10 : ∀ u : Fin 64,
    (640 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 41, 43, 83, 163, 167, 173, 331, 337, 347, 349} : Finset ℕ), ¬ r ∣ 223 * (640 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (640 + (u : ℕ)) →
    640 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard991_223_block11 : ({3, 5, 7, 11, 13, 19, 23, 47, 89, 179, 181, 191, 353, 359, 367, 373, 379, 383} : Finset ℕ) ⊆ avoid991_223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_223_block11 : ∀ u : Fin 64,
    (704 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 19, 23, 47, 89, 179, 181, 191, 353, 359, 367, 373, 379, 383} : Finset ℕ), ¬ r ∣ 223 * (704 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (704 + (u : ℕ)) →
    704 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard991_223_block12 : ({3, 5, 7, 11, 13, 17, 97, 101, 103, 193, 197, 199, 389, 397, 401, 409} : Finset ℕ) ⊆ avoid991_223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_223_block12 : ∀ u : Fin 64,
    (768 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 97, 101, 103, 193, 197, 199, 389, 397, 401, 409} : Finset ℕ), ¬ r ∣ 223 * (768 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (768 + (u : ℕ)) →
    768 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard991_223_block13 : ({3, 5, 7, 11, 13, 19, 53, 107, 109, 211, 419, 421, 431, 433, 439, 443} : Finset ℕ) ⊆ avoid991_223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_223_block13 : ∀ u : Fin 64,
    (832 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 19, 53, 107, 109, 211, 419, 421, 431, 433, 439, 443} : Finset ℕ), ¬ r ∣ 223 * (832 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (832 + (u : ℕ)) →
    832 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard991_223_block14 : ({7} : Finset ℕ) ⊆ avoid991_223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_223_block14 : ∀ u : Fin 1,
    (896 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({7} : Finset ℕ), ¬ r ∣ 223 * (896 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (896 + (u : ℕ)) →
    896 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_223 : ∀ t : Fin 897, (t : ℕ) % 2 = 0 →
    (∀ r ∈ avoid991_223, ¬ r ∣ 223 * (t : ℕ)) →
    ¬ 223 * 223 ∣ 223 * (t : ℕ) →
    (t : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  intro t heven ha hs
  by_cases h0 : (t : ℕ) < 64
  · have hu : (t : ℕ) - 0 < 64 := by omega
    have heq : 0 + ((t : ℕ) - 0) = (t : ℕ) := by omega
    have h := classify991_223_block0 ⟨(t : ℕ) - 0, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_223_block0 hr)) hs
  by_cases h1 : (t : ℕ) < 128
  · have hu : (t : ℕ) - 64 < 64 := by omega
    have heq : 64 + ((t : ℕ) - 64) = (t : ℕ) := by omega
    have h := classify991_223_block1 ⟨(t : ℕ) - 64, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_223_block1 hr)) hs
  by_cases h2 : (t : ℕ) < 192
  · have hu : (t : ℕ) - 128 < 64 := by omega
    have heq : 128 + ((t : ℕ) - 128) = (t : ℕ) := by omega
    have h := classify991_223_block2 ⟨(t : ℕ) - 128, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_223_block2 hr)) hs
  by_cases h3 : (t : ℕ) < 256
  · have hu : (t : ℕ) - 192 < 64 := by omega
    have heq : 192 + ((t : ℕ) - 192) = (t : ℕ) := by omega
    have h := classify991_223_block3 ⟨(t : ℕ) - 192, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_223_block3 hr)) hs
  by_cases h4 : (t : ℕ) < 320
  · have hu : (t : ℕ) - 256 < 64 := by omega
    have heq : 256 + ((t : ℕ) - 256) = (t : ℕ) := by omega
    have h := classify991_223_block4 ⟨(t : ℕ) - 256, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_223_block4 hr)) hs
  by_cases h5 : (t : ℕ) < 384
  · have hu : (t : ℕ) - 320 < 64 := by omega
    have heq : 320 + ((t : ℕ) - 320) = (t : ℕ) := by omega
    have h := classify991_223_block5 ⟨(t : ℕ) - 320, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_223_block5 hr)) hs
  by_cases h6 : (t : ℕ) < 448
  · have hu : (t : ℕ) - 384 < 64 := by omega
    have heq : 384 + ((t : ℕ) - 384) = (t : ℕ) := by omega
    have h := classify991_223_block6 ⟨(t : ℕ) - 384, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_223_block6 hr)) hs
  by_cases h7 : (t : ℕ) < 512
  · have hu : (t : ℕ) - 448 < 64 := by omega
    have heq : 448 + ((t : ℕ) - 448) = (t : ℕ) := by omega
    have h := classify991_223_block7 ⟨(t : ℕ) - 448, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_223_block7 hr)) hs
  by_cases h8 : (t : ℕ) < 576
  · have hu : (t : ℕ) - 512 < 64 := by omega
    have heq : 512 + ((t : ℕ) - 512) = (t : ℕ) := by omega
    have h := classify991_223_block8 ⟨(t : ℕ) - 512, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_223_block8 hr)) hs
  by_cases h9 : (t : ℕ) < 640
  · have hu : (t : ℕ) - 576 < 64 := by omega
    have heq : 576 + ((t : ℕ) - 576) = (t : ℕ) := by omega
    have h := classify991_223_block9 ⟨(t : ℕ) - 576, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_223_block9 hr)) hs
  by_cases h10 : (t : ℕ) < 704
  · have hu : (t : ℕ) - 640 < 64 := by omega
    have heq : 640 + ((t : ℕ) - 640) = (t : ℕ) := by omega
    have h := classify991_223_block10 ⟨(t : ℕ) - 640, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_223_block10 hr)) hs
  by_cases h11 : (t : ℕ) < 768
  · have hu : (t : ℕ) - 704 < 64 := by omega
    have heq : 704 + ((t : ℕ) - 704) = (t : ℕ) := by omega
    have h := classify991_223_block11 ⟨(t : ℕ) - 704, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_223_block11 hr)) hs
  by_cases h12 : (t : ℕ) < 832
  · have hu : (t : ℕ) - 768 < 64 := by omega
    have heq : 768 + ((t : ℕ) - 768) = (t : ℕ) := by omega
    have h := classify991_223_block12 ⟨(t : ℕ) - 768, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_223_block12 hr)) hs
  by_cases h13 : (t : ℕ) < 896
  · have hu : (t : ℕ) - 832 < 64 := by omega
    have heq : 832 + ((t : ℕ) - 832) = (t : ℕ) := by omega
    have h := classify991_223_block13 ⟨(t : ℕ) - 832, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_223_block13 hr)) hs
  have hu : (t : ℕ) - 896 < 1 := by omega
  have heq : 896 + ((t : ℕ) - 896) = (t : ℕ) := by omega
  have h := classify991_223_block14 ⟨(t : ℕ) - 896, hu⟩
  rw [heq] at h
  exact h heven (fun r hr => ha r (guard991_223_block14 hr)) hs

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma table991_223 : ∀ t : Fin 897,
    (∀ r ∈ avoid991_223, ¬ r ∣ 223 * (t : ℕ)) →
    ¬ 223 * 223 ∣ 223 * (t : ℕ) →
    (223 * (t : ℕ) - 1).Prime →
    223 * (t : ℕ) - 1 ∈ ({1783} : Finset ℕ) := by
  intro t ha hs hp
  have heven : (t : ℕ) % 2 = 0 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have ht := classify991_223 t heven ha hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with ht | ht | ht | ht | ht | ht | ht | ht | ht | ht
  all_goals norm_num [ht] at hp
  all_goals norm_num [ht]

def avoid991_991 : Finset ℕ := {3, 5, 7}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma avoid991_991_spec : ∀ r ∈ avoid991_991, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r < 991 := by
  simp only [avoid991_991, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  norm_num [core991]

private lemma guard991_991_block0 : ({3, 5, 7} : Finset ℕ) ⊆ avoid991_991 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_991_block0 : ∀ u : Fin 16,
    (0 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7} : Finset ℕ), ¬ r ∣ 991 * (0 + (u : ℕ))) →
    ¬ 991 * 991 ∣ 991 * (0 + (u : ℕ)) →
    0 + (u : ℕ) ∈ ({2, 4, 8} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_991 : ∀ t : Fin 16, (t : ℕ) % 2 = 0 →
    (∀ r ∈ avoid991_991, ¬ r ∣ 991 * (t : ℕ)) →
    ¬ 991 * 991 ∣ 991 * (t : ℕ) →
    (t : ℕ) ∈ ({2, 4, 8} : Finset ℕ) := by
  intro t heven ha hs
  have hu : (t : ℕ) - 0 < 16 := by omega
  have heq : 0 + ((t : ℕ) - 0) = (t : ℕ) := by omega
  have h := classify991_991_block0 ⟨(t : ℕ) - 0, hu⟩
  rw [heq] at h
  exact h heven (fun r hr => ha r (guard991_991_block0 hr)) hs

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma table991_991 : ∀ t : Fin 16,
    (∀ r ∈ avoid991_991, ¬ r ∣ 991 * (t : ℕ)) →
    ¬ 991 * 991 ∣ 991 * (t : ℕ) →
    (991 * (t : ℕ) - 1).Prime →
    991 * (t : ℕ) - 1 ∈ ({7927} : Finset ℕ) := by
  intro t ha hs hp
  have heven : (t : ℕ) % 2 = 0 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have ht := classify991_991 t heven ha hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with ht | ht | ht
  all_goals norm_num [ht] at hp
  all_goals norm_num [ht]

def avoid991_19531 : Finset ℕ := {3, 5}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma avoid991_19531_spec : ∀ r ∈ avoid991_19531, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r < 19531 := by
  simp only [avoid991_19531, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  norm_num [core991]

private lemma guard991_19531_block0 : ({3, 5} : Finset ℕ) ⊆ avoid991_19531 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19531_block0 : ∀ u : Fin 11,
    (0 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5} : Finset ℕ), ¬ r ∣ 19531 * (0 + (u : ℕ))) →
    ¬ 19531 * 19531 ∣ 19531 * (0 + (u : ℕ)) →
    0 + (u : ℕ) ∈ ({2, 4, 8} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_19531 : ∀ t : Fin 11, (t : ℕ) % 2 = 0 →
    (∀ r ∈ avoid991_19531, ¬ r ∣ 19531 * (t : ℕ)) →
    ¬ 19531 * 19531 ∣ 19531 * (t : ℕ) →
    (t : ℕ) ∈ ({2, 4, 8} : Finset ℕ) := by
  intro t heven ha hs
  have hu : (t : ℕ) - 0 < 11 := by omega
  have heq : 0 + ((t : ℕ) - 0) = (t : ℕ) := by omega
  have h := classify991_19531_block0 ⟨(t : ℕ) - 0, hu⟩
  rw [heq] at h
  exact h heven (fun r hr => ha r (guard991_19531_block0 hr)) hs

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma table991_19531 : ∀ t : Fin 11,
    (∀ r ∈ avoid991_19531, ¬ r ∣ 19531 * (t : ℕ)) →
    ¬ 19531 * 19531 ∣ 19531 * (t : ℕ) →
    (19531 * (t : ℕ) - 1).Prime →
    19531 * (t : ℕ) - 1 ∈ (∅ : Finset ℕ) := by
  intro t ha hs hp
  have heven : (t : ℕ) % 2 = 0 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have ht := classify991_19531 t heven ha hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with ht | ht | ht
  all_goals norm_num [ht] at hp

def avoid991_7927 : Finset ℕ := {3, 5, 7, 11}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma avoid991_7927_spec : ∀ r ∈ avoid991_7927, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r < 7927 := by
  simp only [avoid991_7927, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  norm_num [core991]

private lemma guard991_7927_block0 : ({3, 5, 7, 11} : Finset ℕ) ⊆ avoid991_7927 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_7927_block0 : ∀ u : Fin 26,
    (0 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11} : Finset ℕ), ¬ r ∣ 7927 * (0 + (u : ℕ))) →
    ¬ 7927 * 7927 ∣ 7927 * (0 + (u : ℕ)) →
    0 + (u : ℕ) ∈ ({2, 4, 8, 16} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_7927 : ∀ t : Fin 26, (t : ℕ) % 2 = 0 →
    (∀ r ∈ avoid991_7927, ¬ r ∣ 7927 * (t : ℕ)) →
    ¬ 7927 * 7927 ∣ 7927 * (t : ℕ) →
    (t : ℕ) ∈ ({2, 4, 8, 16} : Finset ℕ) := by
  intro t heven ha hs
  have hu : (t : ℕ) - 0 < 26 := by omega
  have heq : 0 + ((t : ℕ) - 0) = (t : ℕ) := by omega
  have h := classify991_7927_block0 ⟨(t : ℕ) - 0, hu⟩
  rw [heq] at h
  exact h heven (fun r hr => ha r (guard991_7927_block0 hr)) hs

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma table991_7927 : ∀ t : Fin 26,
    (∀ r ∈ avoid991_7927, ¬ r ∣ 7927 * (t : ℕ)) →
    ¬ 7927 * 7927 ∣ 7927 * (t : ℕ) →
    (7927 * (t : ℕ) - 1).Prime →
    7927 * (t : ℕ) - 1 ∈ (∅ : Finset ℕ) := by
  intro t ha hs hp
  have heven : (t : ℕ) % 2 = 0 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have ht := classify991_7927 t heven ha hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with ht | ht | ht | ht
  all_goals norm_num [ht] at hp

def avoid991_1783 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma avoid991_1783_spec : ∀ r ∈ avoid991_1783, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r < 1783 := by
  simp only [avoid991_1783, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  norm_num [core991]

private lemma guard991_1783_block0 : ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) ⊆ avoid991_1783 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_1783_block0 : ∀ u : Fin 64,
    (0 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), ¬ r ∣ 1783 * (0 + (u : ℕ))) →
    ¬ 1783 * 1783 ∣ 1783 * (0 + (u : ℕ)) →
    0 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64} : Finset ℕ) := by
  decide +kernel

private lemma guard991_1783_block1 : ({3, 5, 7, 11, 13, 17, 19, 23, 37, 41, 43, 47, 53} : Finset ℕ) ⊆ avoid991_1783 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_1783_block1 : ∀ u : Fin 49,
    (64 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 37, 41, 43, 47, 53} : Finset ℕ), ¬ r ∣ 1783 * (64 + (u : ℕ))) →
    ¬ 1783 * 1783 ∣ 1783 * (64 + (u : ℕ)) →
    64 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify991_1783 : ∀ t : Fin 113, (t : ℕ) % 2 = 0 →
    (∀ r ∈ avoid991_1783, ¬ r ∣ 1783 * (t : ℕ)) →
    ¬ 1783 * 1783 ∣ 1783 * (t : ℕ) →
    (t : ℕ) ∈ ({2, 4, 8, 16, 32, 64} : Finset ℕ) := by
  intro t heven ha hs
  by_cases h0 : (t : ℕ) < 64
  · have hu : (t : ℕ) - 0 < 64 := by omega
    have heq : 0 + ((t : ℕ) - 0) = (t : ℕ) := by omega
    have h := classify991_1783_block0 ⟨(t : ℕ) - 0, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard991_1783_block0 hr)) hs
  have hu : (t : ℕ) - 64 < 49 := by omega
  have heq : 64 + ((t : ℕ) - 64) = (t : ℕ) := by omega
  have h := classify991_1783_block1 ⟨(t : ℕ) - 64, hu⟩
  rw [heq] at h
  exact h heven (fun r hr => ha r (guard991_1783_block1 hr)) hs

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma table991_1783 : ∀ t : Fin 113,
    (∀ r ∈ avoid991_1783, ¬ r ∣ 1783 * (t : ℕ)) →
    ¬ 1783 * 1783 ∣ 1783 * (t : ℕ) →
    (1783 * (t : ℕ) - 1).Prime →
    1783 * (t : ℕ) - 1 ∈ (∅ : Finset ℕ) := by
  intro t ha hs hp
  have heven : (t : ℕ) % 2 = 0 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have ht := classify991_1783 t heven ha hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with ht | ht | ht | ht | ht | ht
  all_goals norm_num [ht] at hp

theorem successor991_19 {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1)
    (hsq : ¬ 19 * 19 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 19 ≤ r)
    {P : Finset ℕ}
    (hclosed : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → r ∈ P)
    (hlow : ∀ r ∈ P, r ≤ 919 → r ∈ core991)
    (h31 : ¬ 31 ∣ p + 1)
    : p = 37 ∨ p = 151 ∨ p = 607 ∨ p = 19531 ∨ 32774 ≤ p := by
  have ha := avoid_from_support (U := {31}) hclosed hlow hmin
    (by intro r hr; have he := Finset.mem_singleton.mp hr; subst r; exact h31) avoid991_19_spec
  have h := successor_cases (K := 1725) (S := avoid991_19) (U := {37, 151, 607, 19531})
    hp hd ha hsq (fun t hp ha hs => table991_19 t ha hs hp)
  simpa only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceMul, Nat.reduceSub, or_assoc] using h

theorem successor991_223 {p : ℕ} (hp : p.Prime) (hd : 223 ∣ p + 1)
    (hsq : ¬ 223 * 223 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 223 ≤ r)
    {P : Finset ℕ}
    (hclosed : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → r ∈ P)
    (hlow : ∀ r ∈ P, r ≤ 919 → r ∈ core991)
    : p = 1783 ∨ 200030 ≤ p := by
  have ha := avoid_from_support (U := ∅) hclosed hlow hmin
    (by simp) avoid991_223_spec
  have h := successor_cases (K := 897) (S := avoid991_223) (U := {1783})
    hp hd ha hsq (fun t hp ha hs => table991_223 t ha hs hp)
  simpa only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceMul, Nat.reduceSub, or_assoc] using h

theorem successor991_991 {p : ℕ} (hp : p.Prime) (hd : 991 ∣ p + 1)
    (hsq : ¬ 991 * 991 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 991 ≤ r)
    : p = 7927 ∨ 15855 ≤ p := by
  have ha := min_avoids hmin avoid991_991_spec
  have h := successor_cases (K := 16) (S := avoid991_991) (U := {7927})
    hp hd ha hsq (fun t hp ha hs => table991_991 t ha hs hp)
  simpa only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceMul, Nat.reduceSub, or_assoc] using h

theorem successor991_19531 {p : ℕ} (hp : p.Prime) (hd : 19531 ∣ p + 1)
    (hsq : ¬ 19531 * 19531 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 19531 ≤ r)
    : 200001 ≤ p := by
  have ha := min_avoids hmin avoid991_19531_spec
  have h := successor_cases (K := 11) (S := avoid991_19531) (U := ∅)
    hp hd ha hsq (fun t hp ha hs => table991_19531 t ha hs hp)
  rcases h with h | h
  · exact False.elim (Finset.notMem_empty p h)
  · omega

theorem successor991_7927 {p : ℕ} (hp : p.Prime) (hd : 7927 ∣ p + 1)
    (hsq : ¬ 7927 * 7927 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 7927 ≤ r)
    : 200001 ≤ p := by
  have ha := min_avoids hmin avoid991_7927_spec
  have h := successor_cases (K := 26) (S := avoid991_7927) (U := ∅)
    hp hd ha hsq (fun t hp ha hs => table991_7927 t ha hs hp)
  rcases h with h | h
  · exact False.elim (Finset.notMem_empty p h)
  · omega

theorem successor991_1783 {p : ℕ} (hp : p.Prime) (hd : 1783 ∣ p + 1)
    (hsq : ¬ 1783 * 1783 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 1783 ≤ r)
    : 200001 ≤ p := by
  have ha := min_avoids hmin avoid991_1783_spec
  have h := successor_cases (K := 113) (S := avoid991_1783) (U := ∅)
    hp hd ha hsq (fun t hp ha hs => table991_1783 t ha hs hp)
  rcases h with h | h
  · exact False.elim (Finset.notMem_empty p h)
  · omega

def weights991 (b : Bool) (p : ℕ) : ℚ :=
  if p = 3 then (4 / 3) * ((6 / 5) * ((20 / 19) * ((19532 / 19531) * (200002 / 200000)))) else
  if p = 5 then (6 / 5) * ((20 / 19) * ((19532 / 19531) * (200002 / 200000))) else
  if p = 7 then (8 / 7) * (if b then (224 / 223) * ((1784 / 1783) * (200002 / 200000)) else (224 / 223) * (200002 / 200000)) else
  if p = 19 then (20 / 19) * ((19532 / 19531) * (200002 / 200000)) else
  if p = 31 then (32 / 31) * ((992 / 991) * ((7928 / 7927) * (200002 / 200000))) else
  if p = 127 then 1 else
  if p = 223 then (if b then (224 / 223) * ((1784 / 1783) * (200002 / 200000)) else (224 / 223) * (200002 / 200000)) else
  if p = 991 then (992 / 991) * ((7928 / 7927) * (200002 / 200000)) else
  if p = 1783 then (1784 / 1783) * (200002 / 200000) else
  if p = 19531 then (19532 / 19531) * (200002 / 200000) else
  if p = 7927 then (7928 / 7927) * (200002 / 200000) else
  if p = 4111 then (if b then 1 else (4112 / 4111) * ((8222 / 8221) * (200002 / 200000))) else
  if p = 8221 then (8222 / 8221) * (200002 / 200000) else
  if p = 8191 then (8192 / 8191) * ((16382 / 16381) * (200002 / 200000)) else
  if p = 16381 then (16382 / 16381) * (200002 / 200000) else
  if p = 16447 then (16448 / 16447) * (200002 / 200000) else
  ((p : ℚ) + 1) / ((p : ℚ) - 1)

lemma weights991_bounds (b : Bool) {p : ℕ} (hp : 2 ≤ p)
    (hne127 : p ≠ 127) (hne4111 : b = true → p ≠ 4111) :
    1 + 1 / (p : ℚ) ≤ weights991 b p ∧
      weights991 b p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p
    cases b <;> norm_num [weights991]
  by_cases h5 : p = 5
  · subst p
    cases b <;> norm_num [weights991]
  by_cases h7 : p = 7
  · subst p
    cases b <;> norm_num [weights991]
  by_cases h19 : p = 19
  · subst p
    cases b <;> norm_num [weights991]
  by_cases h31 : p = 31
  · subst p
    cases b <;> norm_num [weights991]
  by_cases h127 : p = 127
  · exact (hne127 h127).elim
  by_cases h223 : p = 223
  · subst p
    cases b <;> norm_num [weights991]
  by_cases h991 : p = 991
  · subst p
    cases b <;> norm_num [weights991]
  by_cases h1783 : p = 1783
  · subst p
    cases b <;> norm_num [weights991]
  by_cases h19531 : p = 19531
  · subst p
    cases b <;> norm_num [weights991]
  by_cases h7927 : p = 7927
  · subst p
    cases b <;> norm_num [weights991]
  by_cases h4111 : p = 4111
  · subst p
    cases b with
    | false => norm_num [weights991]
    | true => exact (hne4111 rfl rfl).elim
  by_cases h8221 : p = 8221
  · subst p
    cases b <;> norm_num [weights991]
  by_cases h8191 : p = 8191
  · subst p
    cases b <;> norm_num [weights991]
  by_cases h16381 : p = 16381
  · subst p
    cases b <;> norm_num [weights991]
  by_cases h16447 : p = 16447
  · subst p
    cases b <;> norm_num [weights991]
  simp only [weights991, if_neg h3, if_neg h5, if_neg h7, if_neg h19, if_neg h31, if_neg h127, if_neg h223, if_neg h991, if_neg h1783, if_neg h19531, if_neg h7927, if_neg h4111, if_neg h8221, if_neg h8191, if_neg h16381, if_neg h16447]
  exact ⟨one_add_le_B hp, le_rfl⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem force991_close {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 64 ≤ m) (he : 32 ≤ e) (hcore : core991 ⊆ P)
    (b : Bool) (hno1783 : b = false → 1783 ∉ P)
    (hno4111 : b = true → 4111 ∉ P) : False := by
  classical
  obtain ⟨hclosed, huniq, hsquare⟩ := facts257 hP E
  have hlow : ∀ r ∈ P, r ≤ 919 → r ∈ core991 :=
    low_from_core hP E hcore (by decide) (by norm_num [core991])
  have h127 : 127 ∉ P := by
    intro hp
    have h := hlow 127 hp (by decide)
    norm_num [core991] at h
  have h3 : 3 ∈ P := hcore (by norm_num [core991])
  have h5 : 5 ∈ P := hcore (by norm_num [core991])
  have h7 : 7 ∈ P := hcore (by norm_num [core991])
  have h19 : 19 ∈ P := hcore (by norm_num [core991])
  have h31 : 31 ∈ P := hcore (by norm_num [core991])
  have h223 : 223 ∈ P := hcore (by norm_num [core991])
  have h991 : 991 ∈ P := hcore (by norm_num [core991])
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weights991 b p ∧
      weights991 b p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    exact weights991_bounds b (hP p hp).1.two_le
      (fun h => h127 (h ▸ hp)) (fun hb h => hno4111 hb (h ▸ hp))
  have step : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      weights991 b c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weights991 b p ≤ weights991 b c := by
    intro p hp c hc hd hmin hspec
    have hmn : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → c ≤ r :=
      fun r hr h2 hz => hmin r hr h2 (by simpa using hz)
    have hcl : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → r ∈ P :=
      fun r hr h2 hz => hclosed r hr h2 hz p hp
    have hbp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      have hpe : p = 5 := huniq 3 (by norm_num) (by decide) (by decide)
        p hp 5 h5 hd (by decide)
      subst p
      cases b <;> norm_num [weights991]
    by_cases hc5 : c = 5
    · subst c
      have hpe : p = 19 := huniq 5 (by norm_num) (by decide) (by decide)
        p hp 19 h19 hd (by decide)
      subst p
      cases b <;> norm_num [weights991]
    by_cases hc7 : c = 7
    · subst c
      have hpe : p = 223 := huniq 7 (by norm_num) (by decide) (by decide)
        p hp 223 h223 hd (by decide)
      subst p
      cases b <;> norm_num [weights991]
    by_cases hc31 : c = 31
    · subst c
      have hpe : p = 991 := huniq 31 (by norm_num) (by decide) (by decide)
        p hp 991 h991 hd (by decide)
      subst p
      cases b <;> norm_num [weights991]
    by_cases hc127 : c = 127
    · exact (h127 (hc127 ▸ hc)).elim
    by_cases hc19 : c = 19
    · subst c
      have hn31 : ¬ 31 ∣ p + 1 := by
        intro hdiv
        have hpe : p = 991 := huniq 31 (by norm_num) (by decide) (by decide)
          p hp 991 h991 hdiv (by decide)
        subst p
        norm_num at hd
      rcases successor991_19 (hP p hp).1 hd
          (hsquare 19 (by norm_num) (by decide) (by decide) p hp) hmn hcl hlow hn31 with
        hp37 | hp151 | hp607 | hp19531 | hfar
      · subst p
        have h := hlow 37 hp (by decide)
        norm_num [core991] at h
      · subst p
        have h := hlow 151 hp (by decide)
        norm_num [core991] at h
      · subst p
        have h := hlow 607 hp (by decide)
        norm_num [core991] at h
      · subst p
        cases b <;> norm_num [weights991]
      · have hb := hbp.trans (B_anti (by decide : 2 ≤ 32774) hfar)
        exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 1 + 1 / 19)).trans
          (by cases b <;> norm_num [weights991])
    by_cases hc223 : c = 223
    · subst c
      rcases successor991_223 (hP p hp).1 hd
          (hsquare 223 (by norm_num) (by decide) (by decide) p hp) hmn hcl hlow with hp1783 | hfar
      · subst p
        cases b with
        | false => exact (hno1783 rfl hp).elim
        | true => norm_num [weights991]
      · have hb := hbp.trans (B_anti (by decide : 2 ≤ 200001) (by omega : 200001 ≤ p))
        exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 1 + 1 / 223)).trans
          (by cases b <;> norm_num [weights991])
    by_cases hc991 : c = 991
    · subst c
      rcases successor991_991 (hP p hp).1 hd
          (hsquare 991 (by norm_num) (by decide) (by decide) p hp) hmn with hp7927 | hfar
      · subst p
        cases b <;> norm_num [weights991]
      · have hb := hbp.trans (B_anti (by decide : 2 ≤ 15855) hfar)
        exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 1 + 1 / 991)).trans
          (by cases b <;> norm_num [weights991])
    by_cases hc1783 : c = 1783
    · subst c
      have hfar := successor991_1783 (hP p hp).1 hd (hsquare 1783 (by norm_num) (by decide) (by decide) p hp) hmn
      have hb := hbp.trans (B_anti (by decide : 2 ≤ 200001) hfar)
      exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 1 + 1 / 1783)).trans
        (by cases b <;> norm_num [weights991])
    by_cases hc19531 : c = 19531
    · subst c
      have hfar := successor991_19531 (hP p hp).1 hd (hsquare 19531 (by norm_num) (by decide) (by decide) p hp) hmn
      have hb := hbp.trans (B_anti (by decide : 2 ≤ 200001) hfar)
      exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 1 + 1 / 19531)).trans
        (by cases b <;> norm_num [weights991])
    by_cases hc7927 : c = 7927
    · subst c
      have hfar := successor991_7927 (hP p hp).1 hd (hsquare 7927 (by norm_num) (by decide) (by decide) p hp) hmn
      have hb := hbp.trans (B_anti (by decide : 2 ≤ 200001) hfar)
      exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 1 + 1 / 7927)).trans
        (by cases b <;> norm_num [weights991])
    by_cases hc8221 : c = 8221
    · subst c
      have hfar := successor8221_ge200001 (hP p hp).1 hd hmn (hsquare 8221 (by norm_num) (by decide) (by decide) p hp)
      have hb := hbp.trans (B_anti (by decide : 2 ≤ 200001) hfar)
      exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 1 + 1 / 8221)).trans
        (by cases b <;> norm_num [weights991])
    by_cases hc16381 : c = 16381
    · subst c
      have hfar := successor16381_ge200001 (hP p hp).1 hd hmn (hsquare 16381 (by norm_num) (by decide) (by decide) p hp)
      have hb := hbp.trans (B_anti (by decide : 2 ≤ 200001) hfar)
      exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 1 + 1 / 16381)).trans
        (by cases b <;> norm_num [weights991])
    by_cases hc16447 : c = 16447
    · subst c
      have hfar := successor16447_ge200001 (hP p hp).1 hd hmn (hsquare 16447 (by norm_num) (by decide) (by decide) p hp)
      have hb := hbp.trans (B_anti (by decide : 2 ≤ 200001) hfar)
      exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 1 + 1 / 16447)).trans
        (by cases b <;> norm_num [weights991])
    by_cases hc4111 : c = 4111
    · subst c
      cases b with
      | true => exact (hno4111 rfl hc).elim
      | false =>
        rcases successor4111_cases (hP p hp).1 hd hmn
            (hsquare 4111 (by norm_num) (by decide) (by decide) p hp) with hp8221 | hfar
        · subst p
          norm_num [weights991]
        · have hb := hbp.trans (B_anti (by decide : 2 ≤ 16443) hfar)
          exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 1 + 1 / 4111)).trans
            (by norm_num [weights991])
    by_cases hc8191 : c = 8191
    · subst c
      rcases successor8191_cases (hP p hp).1 hd hmn
          (hsquare 8191 (by norm_num) (by decide) (by decide) p hp) with hp16381 | hfar
      · subst p
        cases b <;> norm_num [weights991]
      · have hb := hbp.trans (B_anti (by decide : 2 ≤ 32763) hfar)
        exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℚ) ≤ 1 + 1 / 8191)).trans
          (by cases b <;> norm_num [weights991])
    exact (hspec (by simp only [weights991, if_neg hc3, if_neg hc5, if_neg hc7, if_neg hc19, if_neg hc31, if_neg hc127, if_neg hc223, if_neg hc991, if_neg hc1783, if_neg hc19531, if_neg hc7927, if_neg hc4111, if_neg hc8221, if_neg hc8191, if_neg hc16381, if_neg hc16447])).elim
  apply close257_tight hP E (by omega : 24 ≤ m) he (weights991 b) hBd step
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases b <;> norm_num [weights991]
  · cases b <;> norm_num [weights991]

theorem exclude991_without1783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 64 ≤ m) (he : 32 ≤ e) (hcore : core991 ⊆ P)
    (hno : 1783 ∉ P) : False := by
  exact force991_close hP E hm he hcore false
    (fun _ => hno) (by simp)

theorem exclude991_without4111 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 64 ≤ m) (he : 32 ≤ e) (hcore : core991 ⊆ P)
    (hno : 4111 ∉ P) : False := by
  exact force991_close hP E hm he hcore true
    (by simp) (fun _ => hno)

end OMA.Rob257Support


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

set_option maxHeartbeats 3000000 in
theorem OMA.Rob257Support.original_support :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2.H1 := by
  classical
  intro n h hS he32 hm16 h3 h5 h7 h13 halt hm64
  obtain ⟨h19, h31, h223, hlift, hcases⟩ :=
    OMA.Rob257Support.Base.forced_support h hS
      (Or.inl ((by decide : 24 ≤ 64).trans hm64)) h3 h5 h7 h13 halt
  refine ⟨Nat.mod_eq_zero_of_dvd (hlift (Nat.dvd_of_mod_eq_zero he32)),
    h19, h31, h223, ?_⟩
  have hn := h.2.ne'
  have hz : Nat.Prime 257 := by norm_num
  have hzsq := ((hS 257).mpr rfl).2.2
  have he2 : 2 ≤ n.factorization 257 :=
    (hz.pow_dvd_iff_le_factorization hn).mp hzsq
  have he : 32 ≤ n.factorization 257 :=
    Nat.le_of_dvd ((by decide : 0 < 2).trans_le he2) (Nat.dvd_of_mod_eq_zero he32)
  have hzmem : 257 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hz, (dvd_pow_self 257 two_ne_zero).trans hzsq, hn⟩
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 257 → n.factorization p = 1 := by
    intro p hp hp2 hpz
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    by_contra hbad
    exact hpz ((hS p).mp
      ⟨hprime, hp2, (hprime.pow_dvd_iff_le_factorization hn).mpr
        ((Nat.two_le_iff _).mpr ⟨Nat.ne_of_gt hpos, hbad⟩)⟩)
  obtain ⟨hP, E⟩ := kernel_balance_one h hzmem (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
  have dvd_of_mem {q : ℕ} (hq : q ∈ P) : q ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).2
  have mem_of_dvd {q : ℕ} (pq : q.Prime) (h2 : q ≠ 2) (hz' : q ≠ 257)
      (hq : q ∣ n) : q ∈ P := by
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨pq, hq, hn⟩⟩,
        fun hqz => hz' (Finset.mem_singleton.mp hqz)⟩
  have m3 := mem_of_dvd (by norm_num) (by decide) (by decide) h3
  have m5 := mem_of_dvd (by norm_num) (by decide) (by decide) h5
  have m7 := mem_of_dvd (by norm_num) (by decide) (by decide) h7
  have m19 := mem_of_dvd (by norm_num) (by decide) (by decide) h19
  have m31 := mem_of_dvd (by norm_num) (by decide) (by decide) h31
  have m223 := mem_of_dvd (by norm_num) (by decide) (by decide) h223
  rcases hcases with ⟨h607, _⟩ | ⟨h991, _⟩
  · refine Or.inl ⟨h607, ?_⟩
    by_cases h3967 : 3967 ∣ n
    · exact Or.inl h3967
    by_cases h4111 : 4111 ∣ n
    · exact Or.inr h4111
    exact (OMA.Rob257Support.force607 hP E hm64 he m3 m5 m7 m19 m31 m223
      (mem_of_dvd (by norm_num) (by decide) (by decide) h607)
      (fun hp => h3967 (dvd_of_mem hp))
      (fun hp => h4111 (dvd_of_mem hp))).elim
  · have m991 := mem_of_dvd (by norm_num) (by decide) (by decide) h991
    have hcore : OMA.Rob257Support.core991 ⊆ P := by
      intro p hp
      simp only [OMA.Rob257Support.core991, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    refine Or.inr ⟨h991, ?_, ?_⟩
    · by_contra h1783
      exact OMA.Rob257Support.exclude991_without1783 hP E hm64 he hcore
        (fun hp => h1783 (dvd_of_mem hp))
    · by_contra h4111
      exact OMA.Rob257Support.exclude991_without4111 hP E hm64 he hcore
        (fun hp => h4111 (dvd_of_mem hp))
namespace Universal257Exponent
theorem divides {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q = 257) :
    2048 ∣ n.factorization 257 := bridge OMA.Proof257No19No31.solve_h3_r2_h1 OMA.Rob257Support.original_support hn rep
end Universal257Exponent
#print axioms Universal257Exponent.divides
