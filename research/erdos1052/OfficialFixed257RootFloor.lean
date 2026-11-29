import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.Fermat
import Mathlib.Algebra.Ring.GeomSum

/-!
# Prime divisors of the repeated-257 source

For a unitary-perfect natural number whose only repeated odd prime is 257,
every odd prime divisor of one plus the full power of 257 is at least 2,795,521.

The supply and uniqueness lemmas, single repeated-prime balance, and specialization
to a unique repeated odd prime are from @adammcarter's public Erdős 1052 reductions
(PRs 915, 1834 and 3768, respectively). For comparison, PR 52751 proves the
1024-divisibility conclusion under the extra hypotheses that 5 divides the number
and 3 does not divide the repeated source. PR 40871 proves the residue-class
conclusion under a binary-source hypothesis. This proof derives the needed
arithmetic directly from the unique-repeated-prime hypothesis. The congruence
modulo 2048 uses Mathlib's prime-divisor theorem for generalized Fermat numbers.

The exhaustive certificate checks every value 1 modulo 6144 below 2,795,521.
It verifies 362 nonprimes, 27 multiplicative-order obstructions, 28 repeated
prime factors in a single shift, and 38 collisions between distinct shifts.
The 108 intermediate primes used by the paths are each verified in Lean.
-/

section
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
end

section
namespace SingleRepeatedRoot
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
set_option maxHeartbeats 2000000 in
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

end SingleRepeatedRoot
end

section
/-- A power-of-two valuation certificate for e and the ordinary
modulo-three root class give a lower bound for each repeated-source root. -/
theorem repeated_root_6144 {z e p : ℕ} (ed : 1024∣e) (hp : p.Prime)
    (p2 : p≠2) (dvd : p∣1+z^e) (r : p%3=1) :
    p%6144=1 ∧ 12289 ≤ p := by
  obtain ⟨u,rfl⟩ := ed
  have seed : p ∣ (z^u)^(2^10)+1 := by
    rw [← pow_mul,show u*2^10=1024*u by omega,Nat.add_comm]
    exact dvd
  obtain ⟨v,hv⟩ := Nat.pow_pow_add_primeFactors_one_lt hp p2 seed
  have cls : p=v*2048+1 := hv
  have mod : p%6144=1 := by omega
  refine ⟨mod,?_⟩
  have large := hp.one_lt
  by_contra! bad
  have only : p=6145 := by omega
  rw [only] at hp
  norm_num at hp
end

section
namespace Fixed257RepeatedFloor
open Finset

private structure Supply (P : Finset ℕ) : Prop where
  next : ∀ {r p : ℕ}, r.Prime → r ≠ 2 → r ≠ 257 → p ∈ P → r ∣ p + 1 → r ∈ P
  one : ∀ {r p q : ℕ}, r.Prime → r ≠ 2 → r ≠ 257 → p ∈ P → q ∈ P →
    r ∣ p + 1 → r ∣ q + 1 → p = q
  square : ∀ {r p : ℕ}, r.Prime → r ≠ 2 → r ≠ 257 → p ∈ P → ¬ r*r ∣ p+1

private def ordinary (r : ℕ) : Prop := r.Prime ∧ r ≠ 2 ∧ r ≠ 257
private def known0 (r : ℕ) : Prop := r=3 ∨ r=5 ∨ r=7 ∨ r=11 ∨ r=13 ∨ r=17 ∨ r=19 ∨ r=23 ∨ r=29
private instance (r : ℕ) : Decidable (known0 r) := by unfold known0; infer_instance
private theorem known0Sound {r : ℕ} : known0 r → ordinary r := by
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact ⟨by norm_num,by decide,by decide⟩

private def known9 (r : ℕ) : Prop := r=37 ∨ r=41 ∨ r=43 ∨ r=53 ∨ r=59 ∨ r=67 ∨ r=71 ∨ r=73 ∨ r=79
private instance (r : ℕ) : Decidable (known9 r) := by unfold known9; infer_instance
private theorem known9Sound {r : ℕ} : known9 r → ordinary r := by
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact ⟨by norm_num,by decide,by decide⟩

private def known18 (r : ℕ) : Prop := r=83 ∨ r=107 ∨ r=131 ∨ r=137 ∨ r=163 ∨ r=173 ∨ r=181 ∨ r=191 ∨ r=197
private instance (r : ℕ) : Decidable (known18 r) := by unfold known18; infer_instance
private theorem known18Sound {r : ℕ} : known18 r → ordinary r := by
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact ⟨by norm_num,by decide,by decide⟩

private def known27 (r : ℕ) : Prop := r=199 ∨ r=211 ∨ r=229 ∨ r=239 ∨ r=241 ∨ r=263 ∨ r=269 ∨ r=283 ∨ r=293
private instance (r : ℕ) : Decidable (known27 r) := by unfold known27; infer_instance
private theorem known27Sound {r : ℕ} : known27 r → ordinary r := by
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact ⟨by norm_num,by decide,by decide⟩

private def known36 (r : ℕ) : Prop := r=347 ∨ r=439 ∨ r=547 ∨ r=571 ∨ r=577 ∨ r=593 ∨ r=601 ∨ r=691 ∨ r=709
private instance (r : ℕ) : Decidable (known36 r) := by unfold known36; infer_instance
private theorem known36Sound {r : ℕ} : known36 r → ordinary r := by
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact ⟨by norm_num,by decide,by decide⟩

private def known45 (r : ℕ) : Prop := r=743 ∨ r=829 ∨ r=877 ∨ r=1013 ∨ r=1049 ∨ r=1051 ∨ r=1181 ∨ r=1201 ∨ r=1229
private instance (r : ℕ) : Decidable (known45 r) := by unfold known45; infer_instance
private theorem known45Sound {r : ℕ} : known45 r → ordinary r := by
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact ⟨by norm_num,by decide,by decide⟩

private def known54 (r : ℕ) : Prop := r=1231 ∨ r=1279 ∨ r=1303 ∨ r=1381 ∨ r=1601 ∨ r=1607 ∨ r=1697 ∨ r=1907 ∨ r=2099
private instance (r : ℕ) : Decidable (known54 r) := by unfold known54; infer_instance
private theorem known54Sound {r : ℕ} : known54 r → ordinary r := by
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact ⟨by norm_num,by decide,by decide⟩

private def known63 (r : ℕ) : Prop := r=2557 ∨ r=2591 ∨ r=3319 ∨ r=4049 ∨ r=4051 ∨ r=4337 ∨ r=4567 ∨ r=5113 ∨ r=5897
private instance (r : ℕ) : Decidable (known63 r) := by unfold known63; infer_instance
private theorem known63Sound {r : ℕ} : known63 r → ordinary r := by
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact ⟨by norm_num,by decide,by decide⟩

private def known72 (r : ℕ) : Prop := r=5953 ∨ r=6899 ∨ r=7639 ∨ r=8731 ∨ r=9133 ∨ r=13267 ∨ r=13337 ∨ r=15277 ∨ r=16069
private instance (r : ℕ) : Decidable (known72 r) := by unfold known72; infer_instance
private theorem known72Sound {r : ℕ} : known72 r → ordinary r := by
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact ⟨by norm_num,by decide,by decide⟩

private def known81 (r : ℕ) : Prop := r=17291 ∨ r=19997 ∨ r=20021 ∨ r=21943 ∨ r=25841 ∨ r=26573 ∨ r=35381 ∨ r=35747 ∨ r=36781
private instance (r : ℕ) : Decidable (known81 r) := by unfold known81; infer_instance
private theorem known81Sound {r : ℕ} : known81 r → ordinary r := by
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact ⟨by norm_num,by decide,by decide⟩

private def known90 (r : ℕ) : Prop := r=39937 ∨ r=47309 ∨ r=65777 ∨ r=89527 ∨ r=101377 ∨ r=259277 ∨ r=265729 ∨ r=319489 ∨ r=473089
private instance (r : ℕ) : Decidable (known90 r) := by unfold known90; infer_instance
private theorem known90Sound {r : ℕ} : known90 r → ordinary r := by
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact ⟨by norm_num,by decide,by decide⟩

private def known99 (r : ℕ) : Prop := r=531457 ∨ r=746497 ∨ r=814081 ∨ r=921601 ∨ r=946177 ∨ r=995329 ∨ r=1053697 ∨ r=1320961 ∨ r=1376257
private instance (r : ℕ) : Decidable (known99 r) := by unfold known99; infer_instance
private theorem known99Sound {r : ℕ} : known99 r → ordinary r := by
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact ⟨by norm_num,by decide,by decide⟩

private def known (r : ℕ) : Prop := known0 r ∨ known9 r ∨ known18 r ∨ known27 r ∨ known36 r ∨ known45 r ∨ known54 r ∨ known63 r ∨ known72 r ∨ known81 r ∨ known90 r ∨ known99 r
private instance (r : ℕ) : Decidable (known r) := by unfold known; infer_instance
private theorem primeOfKnown {r : ℕ} : known r → ordinary r := by
  rintro (h|h|h|h|h|h|h|h|h|h|h|h)
  · exact known0Sound h
  · exact known9Sound h
  · exact known18Sound h
  · exact known27Sound h
  · exact known36Sound h
  · exact known45Sound h
  · exact known54Sound h
  · exact known63Sound h
  · exact known72Sound h
  · exact known81Sound h
  · exact known90Sound h
  · exact known99Sound h

private def path : List ℕ → ℕ → ℕ → Bool
  | [], p, t => decide (p=t)
  | q::qs, p, t => decide (known q ∧ q ∣ p+1) && path qs q t

private theorem path_mem {P : Finset ℕ} (h : Supply P) (xs : List ℕ) {p t : ℕ}
    (hp : p∈P) (ok : path xs p t = true) : t∈P := by
  induction xs generalizing p with
  | nil =>
      have eq : p=t := of_decide_eq_true ok
      exact eq ▸ hp
  | cons q qs ih =>
      rcases Bool.and_eq_true_iff.mp ok with ⟨edge,base⟩
      obtain ⟨kq,dv⟩ := of_decide_eq_true edge
      obtain ⟨pr,h2,h257⟩ := primeOfKnown kq
      exact ih (h.next pr h2 h257 hp dv) base

private def exponent : List Bool → ℕ
  | [] => 0
  | b::bs => exponent bs * 2 + (if b then 1 else 0)

private def residue (q : ℕ) : List Bool → ℕ
  | [] => 1 % q
  | b::bs => ((residue q bs)^2 * (if b then 257 else 1)) % q

private theorem residue_correct (q : ℕ) (bs : List Bool) :
    257 ^ exponent bs ≡ residue q bs [MOD q] := by
  induction bs with
  | nil => simpa [exponent,residue] using (Nat.mod_modEq 1 q).symm
  | cons b bs ih =>
      cases b <;> simp only [exponent,residue,Bool.false_eq_true,if_false,if_true,pow_add,pow_mul,
        pow_zero,pow_one] <;> apply Nat.ModEq.trans _ (Nat.mod_modEq _ q).symm <;>
        exact (ih.pow 2).mul_right _

private theorem order_conflict {e q w : ℕ} (power : 1024 ∣ e) (root : q∣257^e+1)
    (big : 2 < q) (ow : w%2=1) (eq : 257^(1024*w) ≡ 1 [MOD q]) : False := by
  obtain ⟨t,rfl⟩ := power
  have odd := Nat.odd_iff.mpr ow
  have dv : q∣(257^(1024*t))^w+1 :=
    root.trans (by simpa using odd.nat_add_dvd_pow_add_pow (257^(1024*t)) 1)
  have perm : (1024*w)*t=(1024*t)*w := by ring
  have h : (257^(1024*t))^w ≡ 1 [MOD q] := by
    rw [←pow_mul,←perm,pow_mul]
    simpa only [one_pow] using eq.pow t
  have bad : q∣2 := ((h.add_right 1).dvd_iff (dvd_refl q)).mp dv
  exact big.not_ge (Nat.le_of_dvd (by decide) bad)

private inductive Reason
  | composite (r : ℕ)
  | order (w : ℕ) (bits : List Bool)
  | square (t r : ℕ) (xs : List ℕ)
  | collision (t u r : ℕ) (xs ys : List ℕ)

private def test (p : ℕ) : Reason → Bool
  | .composite r => decide (p < 2 ∨ (1 < r ∧ r < p ∧ r∣p))
  | .order w bs => decide (w%2=1 ∧ exponent bs=1024*w ∧ residue p bs=1)
  | .square t r xs => path xs p t && decide (known r ∧ r*r ∣ t+1)
  | .collision t u r xs ys => path xs p t && path ys p u &&
      decide (known r ∧ t≠u ∧ r∣t+1 ∧ r∣u+1)

private theorem sound {e p : ℕ} {P : Finset ℕ} (data : Supply P) (member : p∈P)
    (pr : p.Prime) (large : 2 < p) (power : 1024∣e) (dv : p∣257^e+1)
    (reason : Reason) (ok : test p reason=true) : False := by
  cases reason with
  | composite r =>
      rcases of_decide_eq_true ok with bad|⟨lo,hi,dd⟩
      · omega
      · rcases (Nat.dvd_prime pr).mp dd with eq|eq <;> omega
  | order w bs =>
      obtain ⟨odd,ex,re⟩ := of_decide_eq_true ok
      have eq := residue_correct p bs
      rw [ex,re] at eq
      exact order_conflict power dv large odd eq
  | square t r xs =>
      rcases Bool.and_eq_true_iff.mp ok with ⟨pathTo,sq⟩
      obtain ⟨kr,dd⟩ := of_decide_eq_true sq
      obtain ⟨rp,r2,rz⟩ := primeOfKnown kr
      exact data.square rp r2 rz (path_mem data xs member pathTo) dd
  | collision t u r xs ys =>
      rcases Bool.and_eq_true_iff.mp ok with ⟨ps,wit⟩
      rcases Bool.and_eq_true_iff.mp ps with ⟨pt,pu⟩
      obtain ⟨kr,ne,a,b⟩ := of_decide_eq_true wit
      obtain ⟨rp,r2,rz⟩ := primeOfKnown kr
      exact ne (data.one rp r2 rz (path_mem data xs member pt) (path_mem data ys member pu) a b)

private def table0 : List Reason := [
  .composite 0,
  .composite 5,
  .collision 1229 12289 5 [1229] [],
  .square 71 3 [709, 71],
  .composite 7,
  .composite 31,
  .composite 5,
  .composite 41,
  .composite 13,
  .composite 11,
  .order 15 [false,false,false,false,false,false,false,false,false,false,true,true,true,true],
  .composite 5,
  .composite 17]
set_option maxRecDepth 16384 in
private theorem sound0 : ∀ i : Fin 13, test (6144*(0+i.val)+1) ((table0[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table13 : List Reason := [
  .collision 11 263 3 [39937, 1051, 263, 11] [39937, 1051, 263],
  .square 1049 5 [1049],
  .composite 23,
  .composite 5,
  .composite 149,
  .composite 7,
  .composite 107,
  .composite 11,
  .composite 5,
  .composite 29,
  .composite 251,
  .square 4337 3 [4337],
  .composite 7]
set_option maxRecDepth 16384 in
private theorem sound13 : ∀ i : Fin 13, test (6144*(13+i.val)+1) ((table13[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table26 : List Reason := [
  .composite 5,
  .composite 19,
  .composite 71,
  .composite 17,
  .order 45 [false,false,false,false,false,false,false,false,false,false,true,false,true,true,false,true],
  .composite 5,
  .composite 7,
  .square 293 7 [101377, 293],
  .composite 13,
  .composite 359,
  .composite 5,
  .composite 281,
  .composite 23]
set_option maxRecDepth 16384 in
private theorem sound26 : ∀ i : Fin 13, test (6144*(26+i.val)+1) ((table26[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table39 : List Reason := [
  .composite 7,
  .composite 53,
  .composite 5,
  .composite 11,
  .composite 349,
  .collision 59 5 3 [59] [79, 5],
  .composite 151,
  .composite 5,
  .composite 13,
  .composite 41,
  .collision 29 173 3 [1381, 691, 173, 29] [1381, 691, 173],
  .square 53 3 [21943, 211, 53],
  .composite 5]
set_option maxRecDepth 16384 in
private theorem sound39 : ∀ i : Fin 13, test (6144*(39+i.val)+1) ((table39[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table52 : List Reason := [
  .collision 11 743 3 [43, 11] [743],
  .composite 7,
  .collision 5 59 3 [8731, 59, 5] [8731, 59],
  .composite 37,
  .composite 5,
  .composite 67,
  .composite 461,
  .composite 89,
  .composite 7,
  .composite 5,
  .collision 5 11 3 [5] [11],
  .composite 17,
  .composite 11]
set_option maxRecDepth 16384 in
private theorem sound52 : ∀ i : Fin 13, test (6144*(52+i.val)+1) ((table52[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table65 : List Reason := [
  .composite 19,
  .composite 5,
  .composite 7,
  .collision 17 1607 3 [16069, 1607, 67, 17] [16069, 1607],
  .composite 43,
  .order 105 [false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,true],
  .composite 5,
  .composite 277,
  .composite 13,
  .composite 7,
  .composite 11,
  .composite 5,
  .collision 47309 473089 5 [47309] []]
set_option maxRecDepth 16384 in
private theorem sound65 : ∀ i : Fin 13, test (6144*(65+i.val)+1) ((table65[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table78 : List Reason := [
  .composite 113,
  .composite 61,
  .composite 17,
  .composite 5,
  .composite 127,
  .composite 103,
  .composite 19,
  .composite 367,
  .composite 5,
  .order 261 [false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true],
  .composite 7,
  .composite 41,
  .composite 379]
set_option maxRecDepth 16384 in
private theorem sound78 : ∀ i : Fin 13, test (6144*(78+i.val)+1) ((table78[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table91 : List Reason := [
  .composite 5,
  .composite 37,
  .composite 53,
  .order 141 [false,false,false,false,false,false,false,false,false,false,true,false,true,true,false,false,false,true],
  .composite 7,
  .composite 5,
  .composite 11,
  .composite 31,
  .composite 13,
  .composite 463,
  .composite 5,
  .composite 7,
  .composite 19]
set_option maxRecDepth 16384 in
private theorem sound91 : ∀ i : Fin 13, test (6144*(91+i.val)+1) ((table91[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table104 : List Reason := [
  .collision 11 743 3 [319489, 43, 11] [319489, 743],
  .composite 167,
  .composite 5,
  .composite 23,
  .composite 11,
  .composite 7,
  .collision 5 11 3 [37, 19, 5] [9133, 4567, 571, 11],
  .composite 5,
  .composite 13,
  .order 339 [false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,false,true,false,true],
  .composite 17,
  .order 345 [false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,true],
  .composite 5]
set_option maxRecDepth 16384 in
private theorem sound104 : ∀ i : Fin 13, test (6144*(104+i.val)+1) ((table104[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table117 : List Reason := [
  .composite 449,
  .order 177 [false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,true,false,true],
  .composite 11,
  .collision 1013 737281 13 [4051, 1013] [],
  .composite 5,
  .composite 19,
  .composite 7,
  .composite 67,
  .composite 13,
  .composite 5,
  .composite 751,
  .square 35747 3 [35747],
  .composite 31]
set_option maxRecDepth 16384 in
private theorem sound117 : ∀ i : Fin 13, test (6144*(117+i.val)+1) ((table117[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table130 : List Reason := [
  .composite 7,
  .composite 5,
  .composite 433,
  .square 593 3 [593],
  .composite 139,
  .composite 211,
  .composite 5,
  .composite 7,
  .composite 13,
  .square 854017 11 [],
  .composite 59,
  .composite 5,
  .composite 157]
set_option maxRecDepth 16384 in
private theorem sound130 : ∀ i : Fin 13, test (6144*(130+i.val)+1) ((table130[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table143 : List Reason := [
  .collision 5 25841 3 [25841, 73, 37, 19, 5] [25841],
  .composite 7,
  .collision 13 181 7 [181, 13] [181],
  .composite 5,
  .composite 641,
  .composite 17,
  .composite 233,
  .order 225 [false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,true,true],
  .composite 5,
  .composite 11,
  .composite 23,
  .collision 47309 473089 5 [473089, 47309] [473089],
  .composite 43]
set_option maxRecDepth 16384 in
private theorem sound143 : ∀ i : Fin 13, test (6144*(143+i.val)+1) ((table143[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table156 : List Reason := [
  .composite 5,
  .order 471 [false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,true,true],
  .composite 7,
  .composite 919,
  .composite 19,
  .composite 5,
  .square 241 11 [241],
  .composite 11,
  .composite 13,
  .composite 7,
  .composite 5,
  .composite 29,
  .collision 197 1181 3 [1181, 197] [1181]]
set_option maxRecDepth 16384 in
private theorem sound156 : ∀ i : Fin 13, test (6144*(156+i.val)+1) ((table156[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table169 : List Reason := [
  .order 507 [false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,true,true,true],
  .composite 47,
  .composite 5,
  .composite 7,
  .collision 11 26573 3 [531457, 265729, 26573, 43, 11] [531457, 265729, 26573],
  .composite 11,
  .collision 5 11 3 [877, 439, 5] [877, 439, 11],
  .composite 5,
  .composite 13,
  .square 13337 3 [13337],
  .composite 7,
  .composite 79,
  .composite 5]
set_option maxRecDepth 16384 in
private theorem sound169 : ∀ i : Fin 13, test (6144*(169+i.val)+1) ((table169[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table182 : List Reason := [
  .composite 17,
  .order 549 [false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,true,false,false,false,true],
  .collision 5 191 3 [15277, 7639, 5] [15277, 7639, 191],
  .composite 11,
  .composite 5,
  .composite 193,
  .composite 109,
  .collision 71 20021 3 [20021, 71] [20021],
  .composite 13,
  .composite 5,
  .square 1179649 5 [],
  .composite 7,
  .order 291 [false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,true,false,false,true]]
set_option maxRecDepth 16384 in
private theorem sound182 : ∀ i : Fin 13, test (6144*(182+i.val)+1) ((table182[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table195 : List Reason := [
  .collision 71 1697 3 [1697, 283, 71] [1697],
  .composite 5,
  .collision 131 17291 3 [17291, 131] [17291],
  .composite 19,
  .composite 17,
  .composite 7,
  .composite 5,
  .composite 479,
  .composite 13,
  .square 89527 19 [89527],
  .composite 827,
  .composite 5,
  .composite 7]
set_option maxRecDepth 16384 in
private theorem sound195 : ∀ i : Fin 13, test (6144*(195+i.val)+1) ((table195[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table208 : List Reason := [
  .composite 101,
  .composite 127,
  .composite 523,
  .composite 5,
  .composite 41,
  .composite 1009,
  .composite 7,
  .collision 5 83 3 [3319, 5] [3319, 83],
  .composite 5,
  .composite 19,
  .composite 11,
  .square 269 3 [269],
  .composite 439]
set_option maxRecDepth 16384 in
private theorem sound208 : ∀ i : Fin 13, test (6144*(208+i.val)+1) ((table208[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table221 : List Reason := [
  .composite 5,
  .composite 23,
  .order 669 [false,false,false,false,false,false,false,false,false,false,true,false,true,true,true,false,false,true,false,true],
  .collision 43 1231 11 [43] [1231],
  .composite 29,
  .composite 5,
  .composite 263,
  .composite 7,
  .composite 11,
  .composite 307,
  .composite 5,
  .composite 887,
  .composite 17]
set_option maxRecDepth 16384 in
private theorem sound221 : ∀ i : Fin 13, test (6144*(221+i.val)+1) ((table221[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table234 : List Reason := [
  .square 1601 3 [1601],
  .composite 7,
  .composite 5,
  .composite 89,
  .composite 163,
  .composite 431,
  .composite 11,
  .composite 5,
  .composite 7,
  .collision 19 1279 5 [746497, 73, 37, 19] [746497, 5113, 2557, 1279],
  .composite 269,
  .composite 23,
  .composite 5]
set_option maxRecDepth 16384 in
private theorem sound234 : ∀ i : Fin 13, test (6144*(234+i.val)+1) ((table234[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table247 : List Reason := [
  .order 741 [false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,true,true,true,false,true],
  .composite 389,
  .composite 7,
  .composite 17,
  .composite 5,
  .composite 53,
  .composite 31,
  .composite 29,
  .composite 13,
  .composite 5,
  .order 771 [false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,true],
  .composite 59,
  .composite 79]
set_option maxRecDepth 16384 in
private theorem sound247 : ∀ i : Fin 13, test (6144*(247+i.val)+1) ((table247[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table260 : List Reason := [
  .square 1597441 11 [],
  .composite 5,
  .composite 11,
  .composite 7,
  .composite 47,
  .square 6899 5 [814081, 6899],
  .composite 5,
  .composite 17,
  .composite 13,
  .order 807 [false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,true,false,false,true,true],
  .composite 7,
  .composite 5,
  .composite 167]
set_option maxRecDepth 16384 in
private theorem sound260 : ∀ i : Fin 13, test (6144*(260+i.val)+1) ((table260[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table273 : List Reason := [
  .composite 11,
  .composite 19,
  .square 1907 3 [1907],
  .composite 5,
  .composite 7,
  .order 417 [false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,true],
  .order 837 [false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,true,false,true,true],
  .collision 5 239 3 [239, 5] [239],
  .composite 5,
  .collision 829 1732609 5 [829] [],
  .composite 29,
  .composite 7,
  .order 855 [false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,false,true,true]]
set_option maxRecDepth 16384 in
private theorem sound273 : ∀ i : Fin 13, test (6144*(273+i.val)+1) ((table273[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table286 : List Reason := [
  .composite 5,
  .composite 179,
  .collision 41 1769473 7 [1303, 163, 41] [],
  .composite 103,
  .composite 83,
  .composite 5,
  .square 1794049 5 [],
  .composite 19,
  .composite 13,
  .composite 11,
  .composite 5,
  .composite 109,
  .composite 7]
set_option maxRecDepth 16384 in
private theorem sound286 : ∀ i : Fin 13, test (6144*(286+i.val)+1) ((table286[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table299 : List Reason := [
  .composite 157,
  .collision 11 41 3 [921601, 11] [921601, 163, 41],
  .composite 5,
  .composite 491,
  .composite 1283,
  .composite 113,
  .composite 7,
  .composite 5,
  .composite 13,
  .collision 47309 473089 5 [946177, 473089, 47309] [946177, 473089],
  .composite 101,
  .composite 863,
  .composite 5]
set_option maxRecDepth 16384 in
private theorem sound299 : ∀ i : Fin 13, test (6144*(299+i.val)+1) ((table299[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table312 : List Reason := [
  .composite 7,
  .order 939 [false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,true,true,true],
  .composite 23,
  .composite 31,
  .composite 5,
  .composite 11,
  .composite 17,
  .composite 7,
  .composite 13,
  .composite 5,
  .composite 241,
  .composite 61,
  .square 241 11 [995329, 241]]
set_option maxRecDepth 16384 in
private theorem sound312 : ∀ i : Fin 13, test (6144*(312+i.val)+1) ((table312[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table325 : List Reason := [
  .composite 67,
  .composite 5,
  .composite 43,
  .composite 11,
  .order 987 [false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,false,true,true,true,true],
  .composite 347,
  .composite 5,
  .composite 257,
  .composite 7,
  .collision 5897 35381 3 [35381, 5897] [35381],
  .composite 17,
  .composite 5,
  .composite 23]
set_option maxRecDepth 16384 in
private theorem sound325 : ∀ i : Fin 13, test (6144*(325+i.val)+1) ((table325[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table338 : List Reason := [
  .composite 79,
  .composite 11,
  .composite 7,
  .composite 5,
  .square 2101249 5 [],
  .square 2099 5 [1053697, 2099],
  .composite 181,
  .square 19997 3 [19997],
  .composite 5,
  .composite 7,
  .composite 227,
  .composite 277,
  .composite 11]
set_option maxRecDepth 16384 in
private theorem sound338 : ∀ i : Fin 13, test (6144*(338+i.val)+1) ((table338[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table351 : List Reason := [
  .composite 5,
  .composite 17,
  .composite 1013,
  .composite 7,
  .composite 853,
  .composite 5,
  .composite 1291,
  .composite 47,
  .composite 13,
  .composite 23,
  .composite 5,
  .composite 487,
  .composite 593]
set_option maxRecDepth 16384 in
private theorem sound351 : ∀ i : Fin 13, test (6144*(351+i.val)+1) ((table351[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table364 : List Reason := [
  .collision 577 2236417 17 [65777, 577] [],
  .composite 719,
  .composite 5,
  .square 2254849 5 [],
  .composite 7,
  .composite 17,
  .composite 29,
  .composite 5,
  .composite 11,
  .composite 83,
  .collision 5 23 3 [5953, 229, 5] [5953, 229, 23],
  .composite 7,
  .composite 5]
set_option maxRecDepth 16384 in
private theorem sound364 : ∀ i : Fin 13, test (6144*(364+i.val)+1) ((table364[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table377 : List Reason := [
  .composite 31,
  .composite 197,
  .composite 239,
  .composite 193,
  .composite 5,
  .composite 7,
  .composite 11,
  .composite 61,
  .composite 13,
  .composite 5,
  .order 1161 [false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,false,true,false,false,true],
  .composite 19,
  .composite 7]
set_option maxRecDepth 16384 in
private theorem sound377 : ∀ i : Fin 13, test (6144*(377+i.val)+1) ((table377[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table390 : List Reason := [
  .composite 283,
  .composite 5,
  .composite 67,
  .square 107 3 [13267, 107],
  .composite 11,
  .composite 1499,
  .composite 5,
  .composite 1021,
  .composite 13,
  .composite 29,
  .composite 971,
  .composite 5,
  .square 4049 3 [4049]]
set_option maxRecDepth 16384 in
private theorem sound390 : ∀ i : Fin 13, test (6144*(390+i.val)+1) ((table390[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table403 : List Reason := [
  .composite 7,
  .square 2591 3 [2591],
  .composite 11,
  .composite 5,
  .composite 19,
  .composite 31,
  .order 1227 [false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,true,false,false,true],
  .composite 7,
  .composite 5,
  .composite 139,
  .composite 43,
  .square 199 5 [199],
  .composite 89]
set_option maxRecDepth 16384 in
private theorem sound403 : ∀ i : Fin 13, test (6144*(403+i.val)+1) ((table403[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table416 : List Reason := [
  .composite 5,
  .composite 7,
  .composite 397,
  .order 1257 [false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,false,false,true],
  .composite 17,
  .composite 5,
  .collision 137 259277 3 [259277, 547, 137] [259277],
  .order 1269 [false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,false,false,true],
  .composite 7,
  .composite 37,
  .composite 5,
  .composite 11,
  .composite 29]
set_option maxRecDepth 16384 in
private theorem sound416 : ∀ i : Fin 13, test (6144*(416+i.val)+1) ((table416[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table429 : List Reason := [
  .composite 23,
  .collision 5 83 3 [1320961, 3319, 5] [1320961, 3319, 83],
  .composite 5,
  .collision 17 11 3 [17] [1201, 601, 43, 11],
  .order 1299 [false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,false,false,false,true,false,true],
  .composite 911,
  .composite 59,
  .composite 5,
  .composite 13,
  .composite 7,
  .composite 31,
  .composite 1033,
  .composite 5]
set_option maxRecDepth 16384 in
private theorem sound429 : ∀ i : Fin 13, test (6144*(429+i.val)+1) ((table429[i.val]?).getD (.composite 0))=true := by decide +kernel

private def table442 : List Reason := [
  .square 2715649 5 [],
  .collision 29 347 3 [36781, 347, 29] [36781, 347],
  .composite 73,
  .composite 7,
  .composite 5,
  .composite 107,
  .collision 43 1231 11 [1376257, 43] [1376257, 1231],
  .composite 11,
  .composite 13,
  .composite 5,
  .composite 7,
  .composite 947,
  .composite 17]
set_option maxRecDepth 16384 in
private theorem sound442 : ∀ i : Fin 13, test (6144*(442+i.val)+1) ((table442[i.val]?).getD (.composite 0))=true := by decide +kernel

private theorem covered (j : ℕ) (bound : j<455) : ∃ c : Reason, test (6144*j+1) c=true := by
  by_cases hi0 : j < 13
  · let i : Fin 13 := ⟨j-0,by omega⟩
    have eq : 0+i.val=j := by dsimp [i]; omega
    have ok := sound0 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi13 : j < 26
  · let i : Fin 13 := ⟨j-13,by omega⟩
    have eq : 13+i.val=j := by dsimp [i]; omega
    have ok := sound13 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi26 : j < 39
  · let i : Fin 13 := ⟨j-26,by omega⟩
    have eq : 26+i.val=j := by dsimp [i]; omega
    have ok := sound26 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi39 : j < 52
  · let i : Fin 13 := ⟨j-39,by omega⟩
    have eq : 39+i.val=j := by dsimp [i]; omega
    have ok := sound39 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi52 : j < 65
  · let i : Fin 13 := ⟨j-52,by omega⟩
    have eq : 52+i.val=j := by dsimp [i]; omega
    have ok := sound52 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi65 : j < 78
  · let i : Fin 13 := ⟨j-65,by omega⟩
    have eq : 65+i.val=j := by dsimp [i]; omega
    have ok := sound65 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi78 : j < 91
  · let i : Fin 13 := ⟨j-78,by omega⟩
    have eq : 78+i.val=j := by dsimp [i]; omega
    have ok := sound78 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi91 : j < 104
  · let i : Fin 13 := ⟨j-91,by omega⟩
    have eq : 91+i.val=j := by dsimp [i]; omega
    have ok := sound91 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi104 : j < 117
  · let i : Fin 13 := ⟨j-104,by omega⟩
    have eq : 104+i.val=j := by dsimp [i]; omega
    have ok := sound104 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi117 : j < 130
  · let i : Fin 13 := ⟨j-117,by omega⟩
    have eq : 117+i.val=j := by dsimp [i]; omega
    have ok := sound117 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi130 : j < 143
  · let i : Fin 13 := ⟨j-130,by omega⟩
    have eq : 130+i.val=j := by dsimp [i]; omega
    have ok := sound130 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi143 : j < 156
  · let i : Fin 13 := ⟨j-143,by omega⟩
    have eq : 143+i.val=j := by dsimp [i]; omega
    have ok := sound143 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi156 : j < 169
  · let i : Fin 13 := ⟨j-156,by omega⟩
    have eq : 156+i.val=j := by dsimp [i]; omega
    have ok := sound156 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi169 : j < 182
  · let i : Fin 13 := ⟨j-169,by omega⟩
    have eq : 169+i.val=j := by dsimp [i]; omega
    have ok := sound169 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi182 : j < 195
  · let i : Fin 13 := ⟨j-182,by omega⟩
    have eq : 182+i.val=j := by dsimp [i]; omega
    have ok := sound182 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi195 : j < 208
  · let i : Fin 13 := ⟨j-195,by omega⟩
    have eq : 195+i.val=j := by dsimp [i]; omega
    have ok := sound195 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi208 : j < 221
  · let i : Fin 13 := ⟨j-208,by omega⟩
    have eq : 208+i.val=j := by dsimp [i]; omega
    have ok := sound208 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi221 : j < 234
  · let i : Fin 13 := ⟨j-221,by omega⟩
    have eq : 221+i.val=j := by dsimp [i]; omega
    have ok := sound221 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi234 : j < 247
  · let i : Fin 13 := ⟨j-234,by omega⟩
    have eq : 234+i.val=j := by dsimp [i]; omega
    have ok := sound234 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi247 : j < 260
  · let i : Fin 13 := ⟨j-247,by omega⟩
    have eq : 247+i.val=j := by dsimp [i]; omega
    have ok := sound247 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi260 : j < 273
  · let i : Fin 13 := ⟨j-260,by omega⟩
    have eq : 260+i.val=j := by dsimp [i]; omega
    have ok := sound260 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi273 : j < 286
  · let i : Fin 13 := ⟨j-273,by omega⟩
    have eq : 273+i.val=j := by dsimp [i]; omega
    have ok := sound273 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi286 : j < 299
  · let i : Fin 13 := ⟨j-286,by omega⟩
    have eq : 286+i.val=j := by dsimp [i]; omega
    have ok := sound286 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi299 : j < 312
  · let i : Fin 13 := ⟨j-299,by omega⟩
    have eq : 299+i.val=j := by dsimp [i]; omega
    have ok := sound299 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi312 : j < 325
  · let i : Fin 13 := ⟨j-312,by omega⟩
    have eq : 312+i.val=j := by dsimp [i]; omega
    have ok := sound312 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi325 : j < 338
  · let i : Fin 13 := ⟨j-325,by omega⟩
    have eq : 325+i.val=j := by dsimp [i]; omega
    have ok := sound325 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi338 : j < 351
  · let i : Fin 13 := ⟨j-338,by omega⟩
    have eq : 338+i.val=j := by dsimp [i]; omega
    have ok := sound338 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi351 : j < 364
  · let i : Fin 13 := ⟨j-351,by omega⟩
    have eq : 351+i.val=j := by dsimp [i]; omega
    have ok := sound351 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi364 : j < 377
  · let i : Fin 13 := ⟨j-364,by omega⟩
    have eq : 364+i.val=j := by dsimp [i]; omega
    have ok := sound364 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi377 : j < 390
  · let i : Fin 13 := ⟨j-377,by omega⟩
    have eq : 377+i.val=j := by dsimp [i]; omega
    have ok := sound377 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi390 : j < 403
  · let i : Fin 13 := ⟨j-390,by omega⟩
    have eq : 390+i.val=j := by dsimp [i]; omega
    have ok := sound390 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi403 : j < 416
  · let i : Fin 13 := ⟨j-403,by omega⟩
    have eq : 403+i.val=j := by dsimp [i]; omega
    have ok := sound403 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi416 : j < 429
  · let i : Fin 13 := ⟨j-416,by omega⟩
    have eq : 416+i.val=j := by dsimp [i]; omega
    have ok := sound416 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  by_cases hi429 : j < 442
  · let i : Fin 13 := ⟨j-429,by omega⟩
    have eq : 429+i.val=j := by dsimp [i]; omega
    have ok := sound429 i
    rw [eq] at ok
    exact ⟨_,ok⟩
  let i : Fin 13 := ⟨j-442,by omega⟩
  have eq : 442+i.val=j := by dsimp [i]; omega
  have ok := sound442 i
  rw [eq] at ok
  exact ⟨_,ok⟩

theorem floor_from_balance {a e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q∈P, q.Prime ∧ q≠2 ∧ q≠257)
    (bal : (2^a+1)*(1+257^e)*(∏q∈P,(q+1)) = 2^(a+1)*257^e*(∏q∈P,q))
    (power : 1024∣e) (pr : p.Prime) (res : p%6144=1) (dv : p∣257^e+1) :
    2795521 ≤ p := by
  by_contra! small
  have hz : Nat.Prime 257 := by norm_num
  have core (r : ℕ) (prime : r.Prime) (rd : r∣257^e) : r∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq prime hz).mp (prime.dvd_of_dvd_pow rd))
  obtain ⟨next,_,owner,_,_,square,root,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts (fun q h => ⟨(hP q h).1,(hP q h).2.1⟩) core bal
  have supply : Supply P :=
    ⟨fun hp h2 hn mem dd => next _ hp h2 (by simpa using hn) _ mem dd,
     fun hp h2 hn x y dx dy => owner _ hp h2 (by simpa using hn) _ x _ y dx dy,
     fun hp h2 hn mem => square _ hp h2 (by simpa using hn) _ mem⟩
  have large : 2 < p := by have := pr.two_le; omega
  have mem := root p pr (by omega) (by simp; omega) (by simpa [Nat.add_comm] using dv)
  let j := p / 6144
  have reconstruct : 6144*j+1=p := by dsimp [j]; omega
  have bound : j<455 := by dsimp [j]; omega
  obtain ⟨cert,ok⟩ := covered j bound
  rw [reconstruct] at ok
  exact sound supply mem pr large power dv cert ok

end Fixed257RepeatedFloor
end

namespace Fixed257RepeatedFloor
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- Every odd prime divisor of one plus the full repeated prime power is
at least 2,795,521 when 257 is the unique repeated odd prime. -/
theorem official_root_floor {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q = 257)
    (prime : p.Prime) (odd : Odd p) (root : p ∣ 257^(n.factorization 257)+1) :
    2795521 ≤ p := by
  have p2 : p ≠ 2 := by
    have h := Nat.odd_iff.mp odd
    omega
  have power := Fixed257RepeatedResidues.official_exponent hn rep
  have even : Even (n.factorization 257) :=
    even_iff_two_dvd.mpr ((by decide : 2 ∣ 1024).trans power)
  have shifted : p ∣ 1+257^(n.factorization 257) := by
    simpa only [Nat.add_comm 1] using root
  have mod3 := SingleRepeatedRoot.official_root_class hn rep (by decide) even prime p2 shifted
  have mod6144 := (repeated_root_6144 power prime p2 shifted mod3).1
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨zd,simple⟩ := simple_of_unique_repeated hn.2.ne' rep
  obtain ⟨pr,bal⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz,zd,hn.2.ne'⟩) (by decide) simple
  apply floor_from_balance
    (P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257}:Finset ℕ))) _ bal power prime mod6144 root
  intro r hr
  exact ⟨(pr r hr).1,(pr r hr).2,by simpa using (mem_filter.mp hr).2⟩

end Fixed257RepeatedFloor
