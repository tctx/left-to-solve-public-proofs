import Fixed257ActualDivisorCount
import Mathlib.Data.Nat.Factorization.Induction
set_option maxHeartbeats 2000000
namespace Fixed257RootResidues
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


/-- The seed already contains 257, of residue -1 modulo 3. Squarefreeness
and uniqueness of the supplier of 3 forbid any further -1 prime in it. -/
theorem no_negative_root {A : ℕ} {P : Finset ℕ} (sq : Squarefree A)
    (odd : ¬2∣A) (rem : A%3=2) (z : 257∣A)
    (root : ∀q,q.Prime → q≠2 → q≠257 → q∣A → q∈P)
    (one : ∀p∈P,∀q∈P,3∣p+1 → 3∣q+1 → p=q) {p : ℕ}
    (prime : p.Prime) (p257 : p≠257) (neg : p%3=2) : ¬p∣A := by
  intro d
  have hz : Nat.Prime 257 := by norm_num
  have cop := (Nat.coprime_primes hz prime).mpr p257.symm
  obtain ⟨y,eq⟩ := cop.mul_dvd_of_dvd_of_dvd z d
  have remy : y%3=2 := by
    rw [eq,Nat.mul_mod, Nat.mul_mod 257 p,neg] at rem
    norm_num at rem
    omega
  obtain ⟨q,qp,qy,qr⟩ := residue_factor y remy
  have qa : q∣A := eq ▸ dvd_mul_of_dvd_right qy _
  have simple := Nat.squarefree_iff_prime_squarefree.mp sq q qp
  have no : ¬q∣257*p := fun h => simple (eq ▸ Nat.mul_dvd_mul h qy)
  have q257 : q≠257 := fun h => no (h ▸ dvd_mul_right 257 p)
  have qne : q≠p := fun h => no (h ▸ dvd_mul_left p 257)
  have p2 : p≠2 := fun h => odd (h ▸ d)
  have q2 : q≠2 := fun h => odd (h ▸ qa)
  exact qne (one q (root q qp q2 q257 qa) p (root p prime p2 p257 d) (by omega) (by omega))

theorem ordinary_seed_residue {m e p : ℕ} {P : Finset ℕ} (hm : Odd m)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (val : (2^(8*m)+1).factorization 257=1) (hp : p.Prime) (ne : p≠257)
    (neg : p%3=2) : ¬p∣256^m+1 := by
  have hz : Nat.Prime 257 := by norm_num
  have scale : 2^(8*m)+1=256^m+1 := by rw [pow_mul]; rfl
  have comp := Fixed257ActualDivisorCount.seed_squarefree hm hP bal val
  have z := (hz.dvd_iff_one_le_factorization (show 256^m+1≠0 by positivity)).mpr
    (by rw [← scale,val])
  have core (r : ℕ) (rp : r.Prime) (rd : r∣257^e) : r∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp hz).mp (rp.dvd_of_dvd_pow rd))
  obtain ⟨_,root,own,_,_,_,_,_⟩ := OriginalSupply.facts (fun q h => ⟨(hP q h).1,(hP q h).2.1⟩) core bal
  have odd : ¬2∣256^m+1 := by
    have h : 2∣256^m := (by decide : 2∣256).trans (dvd_pow_self _ hm.pos.ne')
    omega
  have rem : (256^m+1)%3=2 := by
    have h := (show (256:ℕ) ≡ 1 [MOD 3] by decide).pow m
    simp only [one_pow] at h
    change 256^m%3=1%3 at h
    rw [Nat.add_mod,h]
    decide
  apply no_negative_root comp odd rem z _ (own 3 (by decide) (by decide) (by decide)) hp ne neg
  intro q qp q2 q257 d
  exact root q qp q2 (by simpa using q257) (scale ▸ d)
#print axioms ordinary_seed_residue
end Fixed257RootResidues
