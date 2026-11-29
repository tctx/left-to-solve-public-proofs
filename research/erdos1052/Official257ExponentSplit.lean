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

set_option maxHeartbeats 2000000
namespace SingleRepeatedRoot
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




/-- For an even positive exponent at the sole repeated odd prime z≠3,
every odd prime dividing 1+z^e has residue 1 modulo 3. -/
theorem root_class {a e z : ℕ} {P : Finset ℕ} (even : Even e) (ez : e≠0)
    (hz : Nat.Prime z) (z2 : z≠2) (z3 : z≠3)
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠z)
    (bal : (2^a+1)*(1+z^e)*(∏p∈P,(p+1))=2^(a+1)*z^e*(∏p∈P,p))
    (p : ℕ) (hp : p.Prime) (p2 : p≠2) (dp : p∣1+z^e) : p%3=1 := by
  have pz : ¬3∣z := fun d => z3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hz).mp d).symm
  have zodd := (Nat.odd_iff.mp (hz.odd_of_ne_two z2))
  have sq3 : z^2 ≡ 1 [MOD 3] := by
    change z^2%3=1
    rw [pow_two,Nat.mul_mod]
    rcases (show z%3=1 ∨ z%3=2 by omega) with h|h <;> rw [h] <;> decide
  have sq4 : z^2 ≡ 1 [MOD 4] := by
    change z^2%4=1
    rw [pow_two,Nat.mul_mod]
    rcases (show z%4=1 ∨ z%4=3 by omega) with h|h <;> rw [h] <;> decide
  have residue (M : ℕ) (sq : z^2 ≡ 1 [MOD M]) : z^e ≡ 1 [MOD M] := by
    obtain ⟨k,split⟩ := even
    rw [show e=2*k by omega,pow_mul]
    simpa only [one_pow] using sq.pow k
  have rem3 : (1+z^e)%3=2 := by rw [Nat.add_mod,show z^e%3=1%3 from residue 3 sq3]
  have rem4 : (1+z^e)%4=2 := by rw [Nat.add_mod,show z^e%4=1%4 from residue 4 sq4]
  have pp : ∀ q∈P,q.Prime ∧ q≠2 := fun q h => ⟨(pr q h).1,(pr q h).2.1⟩
  have core (r : ℕ) (rp : r.Prime) (rd : r∣z^e) : r∈({z}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp hz).mp (rp.dvd_of_dvd_pow rd))
  obtain ⟨_,_,own,_,_,_,root,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts pp core bal
  have notz : ¬z∣1+z^e := by
    have dz := dvd_pow_self z ez
    intro wrong
    have one := (Nat.dvd_add_left dz).mp wrong
    exact hz.not_dvd_one one
  have nonzero : p%3≠0 := by
    intro zero
    have dv3 := (Nat.dvd_of_mod_eq_zero zero).trans dp
    omega
  by_contra wrong
  have r : p%3=2 := by omega
  have pn : p≠z := fun h => notz (h ▸ dp)
  have two : 2∣1+z^e := by omega
  obtain ⟨y,eq⟩ := ((Nat.coprime_primes Nat.prime_two hp).mpr p2.symm).mul_dvd_of_dvd_of_dvd two dp
  have yr : y%3=2 := by
    rw [eq,Nat.mul_mod,Nat.mul_mod 2 p,r] at rem3
    norm_num at rem3
    omega
  obtain ⟨q,qp,dq,qr⟩ := residue_factor y yr
  have qd : q∣1+z^e := eq ▸ dvd_mul_of_dvd_right dq _
  have q2 : q≠2 := by
    intro h
    obtain ⟨t,et⟩ := h ▸ dq
    have four : 4∣1+z^e := ⟨p*t,by rw [eq,et]; ring⟩
    omega
  have qz : q≠z := fun h => notz (h ▸ qd)
  have same := own 3 (by decide) (by decide) (by simpa using z3.symm)
    q (root q qp q2 (by simpa using qz) qd) p (root p hp p2 (by simpa using pn) dp) (by omega) (by omega)
  subst q
  have dbl : p*p∣1+z^e := eq ▸ Nat.mul_dvd_mul (dvd_mul_left p 2) dq
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.S_sq pp core bal hp p2 (by simpa using pn) ((dvd_mul_of_dvd_right dbl _).mul_right _)
end SingleRepeatedRoot

namespace SingleRepeatedRoot
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
theorem official_root_class {n z p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q : ℕ, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=z)
    (z3 : z≠3) (even : Even (n.factorization z)) (prime : p.Prime) (p2 : p≠2)
    (dv : p∣1+z^(n.factorization z)) : p%3=1 := by
  have ⟨zp,z2,_⟩ := (rep z).mpr rfl
  obtain ⟨zd,simple⟩ := simple_of_unique_repeated hn.2.ne' rep
  obtain ⟨pr,bal⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨zp,zd,hn.2.ne'⟩) z2 simple
  apply root_class even (zp.factorization_pos_of_dvd hn.2.ne' zd).ne' zp z2 z3 _ bal p prime p2 dv
  intro r h
  exact ⟨(pr r h).1,(pr r h).2,by simpa using (mem_filter.mp h).2⟩

theorem forbidden_base_class {n z p t u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q : ℕ, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=z)
    (z3 : z≠3) (tp : 0 < t) (exp : n.factorization z=2^t*u) (odd : Odd u)
    (prime : p.Prime) (p2 : p≠2) (rem : p%3=2) : ¬p∣z^(2^t)+1 := by
  intro dvd
  have even : Even (n.factorization z) := by
    rw [exp]
    exact (even_two.pow_of_ne_zero tp.ne').mul_right _
  have lift : z^(2^t)+1 ∣ 1+z^(n.factorization z) := by
    rw [exp,pow_mul,Nat.add_comm 1]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (z^(2^t)) 1
  have h := official_root_class hn rep z3 even prime p2 (dvd.trans lift)
  omega
end SingleRepeatedRoot
namespace Fixed257OrderGaps
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem no_4096 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀ p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    {u : ℕ} (odd : Odd u) (eq : e=4096*u) : False := by
  have hz : Nat.Prime 257 := by norm_num
  have core (r : ℕ) (rp : r.Prime) (rd : r∣257^e) : r∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp hz).mp (rp.dvd_of_dvd_pow rd))
  obtain ⟨shift,_,own,_,_,_,root,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts (fun q h => ⟨(pr q h).1,(pr q h).2.1⟩) core bal
  have dv : 319489 ∣ 1+257^e := by
    rw [eq,pow_mul,Nat.add_comm 1]
    exact (by decide +kernel : 319489∣257^4096+1).trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow ((257:ℕ)^4096) 1)
  have h319489 := root 319489 (by norm_num) (by decide) (by decide) dv
  have h5 := shift 5 (by norm_num) (by decide) (by decide) 319489 h319489 (by decide)
  have h743 := shift 743 (by norm_num) (by decide) (by decide) 319489 h319489 (by decide)
  exact (by decide : (5:ℕ)≠743) (own 3 (by decide) (by decide) (by decide) 5 h5 743 h743 (by decide) (by decide))

theorem no_3072 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀ p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    {u : ℕ} (odd : Odd u) (eq : e=3072*u) : False := by
  have hz : Nat.Prime 257 := by norm_num
  have core (r : ℕ) (rp : r.Prime) (rd : r∣257^e) : r∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp hz).mp (rp.dvd_of_dvd_pow rd))
  obtain ⟨shift,_,own,_,_,_,root,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts (fun q h => ⟨(pr q h).1,(pr q h).2.1⟩) core bal
  have dv : 1130497 ∣ 1+257^e := by
    rw [eq,pow_mul,Nat.add_comm 1]
    exact (by decide +kernel : 1130497∣257^3072+1).trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow ((257:ℕ)^3072) 1)
  have h1130497 := root 1130497 (by norm_num) (by decide) (by decide) dv
  have h37 := shift 37 (by norm_num) (by decide) (by decide) 1130497 h1130497 (by decide)
  have h19 := shift 19 (by norm_num) (by decide) (by decide) 37 h37 (by decide)
  have h5 := shift 5 (by norm_num) (by decide) (by decide) 19 h19 (by decide)
  have h15277 := shift 15277 (by norm_num) (by decide) (by decide) 1130497 h1130497 (by decide)
  have h7639 := shift 7639 (by norm_num) (by decide) (by decide) 15277 h15277 (by decide)
  have h191 := shift 191 (by norm_num) (by decide) (by decide) 7639 h7639 (by decide)
  exact (by decide : (5:ℕ)≠191) (own 3 (by decide) (by decide) (by decide) 5 h5 191 h191 (by decide) (by decide))
end Fixed257OrderGaps

namespace Fixed257OrderGaps
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
theorem layers {a e : ℕ} {P : Finset ℕ}
    (pr : ∀ p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    ((∃ u, Odd u ∧ ¬3∣u ∧ ¬13∣u ∧ e=1024*u) ∨ 131072∣e) := by
  by_cases ez : e=0
  · exact Or.inr (ez ▸ dvd_zero _)
  have hz : Nat.Prime 257 := by norm_num
  have core (r : ℕ) (rp : r.Prime) (rd : r∣257^e) : r∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp hz).mp (rp.dvd_of_dvd_pow rd))
  obtain ⟨shift,_,own,_,_,square,root,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts (fun q h => ⟨(pr q h).1,(pr q h).2.1⟩) core bal
  have lift (k p : ℕ) (fv : p∣257^k+1) (u : ℕ) (ou : Odd u) (split : e=k*u) : p∣1+257^e := by
    rw [split,pow_mul,Nat.add_comm 1]
    exact fv.trans (by simpa only [one_pow] using ou.nat_add_dvd_pow_add_pow ((257:ℕ)^k) 1)
  have ev := Fixed257RepeatedResidues.even_exponent pr bal
  have rem := SingleRepeatedRoot.root_class ev ez hz (by decide) (by decide) pr bal
  have d1024 := Fixed257RepeatedResidues.unconditional_1024 pr bal
  by_cases d2048 : 2048∣e
  · right
    have d4096 : 4096∣e := by
      by_contra bad
      obtain ⟨u,hu⟩ := d2048
      have ou : Odd u := Nat.odd_iff.mpr (by omega)
      have dv := lift 2048 114689 (by decide +kernel) u ou hu
      exact (by decide : ¬(114689:ℕ)%3=1) (rem 114689 (by norm_num) (by decide) dv)
    have d8192 : 8192∣e := by
      by_contra bad
      obtain ⟨u,hu⟩ := d4096
      have ou : Odd u := Nat.odd_iff.mpr (by omega)
      exact no_4096 pr bal ou hu
    have d16384 : 16384∣e := by
      by_contra bad
      obtain ⟨u,hu⟩ := d8192
      have ou : Odd u := Nat.odd_iff.mpr (by omega)
      have dv := lift 8192 124665857 (by decide +kernel) u ou hu
      exact (by decide : ¬(124665857:ℕ)%3=1) (rem 124665857 (by norm_num) (by decide) dv)
    have d32768 : 32768∣e := by
      by_contra bad
      obtain ⟨u,hu⟩ := d16384
      have ou : Odd u := Nat.odd_iff.mpr (by omega)
      have dv := lift 16384 163841 (by decide +kernel) u ou hu
      exact (by decide : ¬(163841:ℕ)%3=1) (rem 163841 (by norm_num) (by decide) dv)
    have d65536 : 65536∣e := by
      by_contra bad
      obtain ⟨u,hu⟩ := d32768
      have ou : Odd u := Nat.odd_iff.mpr (by omega)
      have dv := lift 32768 11272193 (by decide +kernel) u ou hu
      exact (by decide : ¬(11272193:ℕ)%3=1) (rem 11272193 (by norm_num) (by decide) dv)
    have d131072 : 131072∣e := by
      by_contra bad
      obtain ⟨u,hu⟩ := d65536
      have ou : Odd u := Nat.odd_iff.mpr (by omega)
      have dv := lift 65536 786433 (by decide +kernel) u ou hu
      have h := root 786433 (by norm_num) (by decide) (by decide) dv
      have j := shift 35747 (by norm_num) (by decide) (by decide) 786433 h (by decide)
      exact square 3 (by decide) (by decide) (by decide) 35747 j (by decide)
    exact d131072
  · left
    obtain ⟨u,hu⟩ := d1024
    have ou : Odd u := Nat.odd_iff.mpr (by omega)
    refine ⟨u,ou,?_,?_,hu⟩
    · rintro ⟨v,hv⟩
      exact no_3072 pr bal (Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ou; omega)) (by omega : e=3072*v)
    · rintro ⟨v,hv⟩
      have ov : Odd v := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ou; omega)
      have dv := lift 13312 79873 (by decide +kernel) v ov (by omega)
      have h79873 := root 79873 (by norm_num) (by decide) (by decide) dv
      have h39937 := shift 39937 (by norm_num) (by decide) (by decide) 79873 h79873 (by decide)
      have h1051 := shift 1051 (by norm_num) (by decide) (by decide) 39937 h39937 (by decide)
      have h263 := shift 263 (by norm_num) (by decide) (by decide) 1051 h1051 (by decide)
      have h11 := shift 11 (by norm_num) (by decide) (by decide) 263 h263 (by decide)
      exact (by decide : (263:ℕ)≠11) (own 3 (by decide) (by decide) (by decide) 263 h263 11 h11 (by decide) (by decide))
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
theorem official_layers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) :
    ((∃ u, Odd u ∧ ¬3∣u ∧ ¬13∣u ∧ n.factorization 257=1024*u) ∨ 131072∣n.factorization 257) := by
  obtain ⟨zd,simple⟩ := simple_of_unique_repeated hn.2.ne' rep
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨pr,bal⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz,zd,hn.2.ne'⟩) (by decide) simple
  apply layers (P := (n.primeFactors.erase 2).filter (fun p => p∉({257}:Finset ℕ))) _ bal
  intro p hp
  exact ⟨(pr p hp).1,(pr p hp).2,by simpa using (mem_filter.mp hp).2⟩
#print axioms official_layers
end Fixed257OrderGaps

namespace HighLayerWitnesses

def residue (z p : ℕ) : ℕ → ℕ
  | 0 => z % p
  | t+1 => let x := residue z p t; (x*x)%p

theorem correct (z p t : ℕ) : residue z p t = z^(2^t)%p := by
  induction t with
  | zero => simp [residue]
  | succ t ih =>
    rw [residue,ih,pow_succ,pow_mul,pow_two,← Nat.mul_mod]

theorem witness {z p t : ℕ} (h : (residue z p t + 1)%p=0) : p∣z^(2^t)+1 := by
  apply Nat.dvd_of_mod_eq_zero
  simpa only [correct,Nat.mod_add_mod] using h
theorem witness_17_409993217 : 409993217 ∣ (257:ℕ)^(2^17)+1 := witness (by decide +kernel)
#print axioms witness_17_409993217
theorem witness_18_26214401 : 26214401 ∣ (257:ℕ)^(2^18)+1 := witness (by decide +kernel)
#print axioms witness_18_26214401
theorem witness_20_715128833 : 715128833 ∣ (257:ℕ)^(2^20)+1 := witness (by decide +kernel)
#print axioms witness_20_715128833
theorem witness_21_10410262529 : 10410262529 ∣ (257:ℕ)^(2^21)+1 := witness (by decide +kernel)
#print axioms witness_21_10410262529
theorem witness_36_762236435955713 : 762236435955713 ∣ (257:ℕ)^(2^36)+1 := witness (by decide +kernel)
#print axioms witness_36_762236435955713
end HighLayerWitnesses

namespace SingleRepeatedRoot
/-- An odd divisor in residue class 2 modulo 3 certifies a forbidden
layer whether or not the divisor itself is prime. -/
theorem composite_obstruction {n z c t u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z)
    (z3 : z≠3) (tp : 0<t) (exp : n.factorization z=2^t*u) (ou : Odd u)
    (co : Odd c) (cr : c%3=2) (cd : c∣z^(2^t)+1) : False := by
  obtain ⟨p,prime,div,rem⟩ := residue_factor c cr
  have p2 : p≠2 := by
    intro eq
    subst p
    exact (Nat.not_even_iff_odd.mpr co) (even_iff_two_dvd.mpr div)
  exact forbidden_base_class hn rep z3 tp exp ou prime p2 rem (div.trans cd)

/-- Five additional exact 2-adic valuations are impossible for the
exponent of the sole repeated odd prime 257. -/
theorem high_layers {n t u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (exp : n.factorization 257=2^t*u) (ou : Odd u)
    (layer : t=17 ∨ t=18 ∨ t=20 ∨ t=21 ∨ t=36) : False := by
  rcases layer with h|h|h|h|h <;> subst t
  · exact composite_obstruction hn rep (by decide) (by decide) exp ou (by decide) (by decide) HighLayerWitnesses.witness_17_409993217
  · exact composite_obstruction hn rep (by decide) (by decide) exp ou (by decide) (by decide) HighLayerWitnesses.witness_18_26214401
  · exact composite_obstruction hn rep (by decide) (by decide) exp ou (by decide) (by decide) HighLayerWitnesses.witness_20_715128833
  · exact composite_obstruction hn rep (by decide) (by decide) exp ou (by decide) (by decide) HighLayerWitnesses.witness_21_10410262529
  · exact composite_obstruction hn rep (by decide) (by decide) exp ou (by decide) (by decide) HighLayerWitnesses.witness_36_762236435955713
#print axioms high_layers
end SingleRepeatedRoot

namespace Fixed257OrderGaps
/-- On the original unitary-perfect branch the exponent either has
dyadic valuation ten with two forbidden odd factors, or is a multiple
of 524288. -/
theorem exponent_split {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) :
    (∃ u, Odd u ∧ ¬3∣u ∧ ¬13∣u ∧ n.factorization 257=1024*u) ∨ 524288∣n.factorization 257 := by
  rcases official_layers hn rep with h | d17
  · exact Or.inl h
  right
  have d18 : 262144∣n.factorization 257 := by
    by_contra bad
    obtain ⟨u,hu⟩ := d17
    have ou : Odd u := Nat.odd_iff.mpr (by omega)
    exact SingleRepeatedRoot.high_layers (t:=17) hn rep hu ou (by decide)
  by_contra bad
  obtain ⟨u,hu⟩ := d18
  have ou : Odd u := Nat.odd_iff.mpr (by omega)
  exact SingleRepeatedRoot.high_layers (t:=18) hn rep hu ou (by decide)

/-- Four exponents survive these necessary conditions below 16384. -/
theorem small_exponents {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (small : n.factorization 257<16384) :
    n.factorization 257=1024 ∨ n.factorization 257=5120 ∨
    n.factorization 257=7168 ∨ n.factorization 257=11264 := by
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨_,_,sq⟩ := (rep 257).mpr rfl
  have pos := hz.factorization_pos_of_dvd hn.2.ne' ((dvd_pow_self (257:ℕ) (by decide : 2≠0)).trans sq)
  rcases exponent_split hn rep with ⟨u,hu,h3,h13,he⟩ | he
  · have par := Nat.odd_iff.mp hu
    have lt : u < 16 := by omega
    have tab : ∀ v : Fin 16, v.val%2=1 → ¬3∣v.val → ¬13∣v.val → v.val=1 ∨ v.val=5 ∨ v.val=7 ∨ v.val=11 := by decide
    rcases tab ⟨u,lt⟩ par h3 h13 with hh|hh|hh|hh <;> change u=_ at hh <;> omega
  · omega
#print axioms exponent_split
#print axioms small_exponents
end Fixed257OrderGaps
