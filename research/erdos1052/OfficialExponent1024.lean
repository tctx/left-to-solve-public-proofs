import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Induction
set_option maxHeartbeats 2000000
namespace Fixed257RepeatedResidues
open Finset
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
#print axioms exponent_multiple
end Fixed257RepeatedResidues
namespace Fixed257RepeatedResidues
open Finset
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
#print axioms even_exponent
end Fixed257RepeatedResidues

namespace Fixed257RepeatedResidues
open Finset
theorem unconditional_1024 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    1024∣e := exponent_multiple (even_exponent pr bal) pr bal
#print axioms unconditional_1024
end Fixed257RepeatedResidues


namespace Fixed257RepeatedResidues
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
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
#print axioms official_exponent
end Fixed257RepeatedResidues
