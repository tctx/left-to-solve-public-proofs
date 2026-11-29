import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Induction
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
#print axioms root_class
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
#print axioms official_root_class
#print axioms forbidden_base_class
end SingleRepeatedRoot


/- Exact, kernel-computable witnesses for divisors of repeated squaring layers. -/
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
