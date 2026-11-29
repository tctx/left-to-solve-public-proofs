import Fixed257ActualDivisorCount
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
  obtain ⟨_,_,own,_,_,_,root,_⟩ := OriginalSupply.facts pp core bal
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
  exact OriginalSupply.S_sq pp core bal hp p2 (by simpa using pn) ((dvd_mul_of_dvd_right dbl _).mul_right _)
#print axioms root_class
end SingleRepeatedRoot
