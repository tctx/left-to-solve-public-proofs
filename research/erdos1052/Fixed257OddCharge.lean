import Fixed257ActualDivisorCount
import SmallFibreForest
import NonsquarefreeFibreConclusion

namespace Fixed257ActualDivisorCount
open Finset ArithmeticFunction UniqueFactorizationMonoid BinaryFibreFactorization
open Fixed257CanonicalFibre

private theorem mass_product {P : Finset ℕ} {d : ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) :
    mass P d = ∏p∈vertices P d,(1+1/(p:ℚ)) := by
  classical
  have sub : vertices P d ⊆ P := Finset.filter_subset _ _
  apply Finset.prod_congr rfl
  intro p hp
  have nz : (p:ℚ) ≠ 0 := by exact_mod_cast (hP p (sub hp)).1.ne_zero
  rw [add_div, div_self nz]

/-- A zero-charge fibre of sufficiently small mass is a closed ordinary forest.
The Euler bound forces every vertex above X; closure excludes residue 2 modulo 3. -/
private theorem local_forest {m e d X : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (zero : charge P d=0) (x3 : 3≤X)
    (high : (∏p∈vertices P d,(1+1/(p:ℚ))) < 1+1/(X:ℚ)) :
    let T := vertices P d
    (∀p∈T,p.Prime ∧ X<p ∧ p%3=1) ∧
    (∀p∈T,∀r,r.Prime → r≠2 → r∣p+1 → r∈T) ∧
    (∀q∈T,∀p∈T,¬q*q∣p+1) ∧
    (∀q∈T,∀p∈T,∀z∈T,q∣p+1 → q∣z+1 → p=z) := by
  classical
  let T := vertices P d
  have sub : T⊆P := Finset.filter_subset _ _
  have size (p : ℕ) (hp : p∈T) : X<p := by
    have pos : 0<(p:ℚ) := by exact_mod_cast (hP p (sub hp)).1.pos
    have lower : 1+1/(p:ℚ) ≤ ∏q∈T,(1+1/(q:ℚ)) := by
      rw [← Finset.mul_prod_erase T (fun q : ℕ => 1+1/(q:ℚ)) hp]
      exact le_mul_of_one_le_right (by positivity)
        (Finset.one_le_prod (fun q _ => le_add_of_nonneg_right (by positivity)))
    by_contra! notBig
    have rev := one_div_le_one_div_of_le pos (by exact_mod_cast notBig : (p:ℚ)≤X)
    exact (lt_of_le_of_lt lower high).not_ge (by linarith)
  have hz : Nat.Prime 257 := by norm_num
  have core (q : ℕ) (hq : q.Prime) (dvd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow dvd))
  have primes (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 := ⟨(hP p hp).1,(hP p hp).2.1⟩
  have outside {p : ℕ} (hp : p∈P) : p∉({257}:Finset ℕ) := by simpa using (hP p hp).2.2
  obtain ⟨shift,_,own,_,_,simple,_,_⟩ := OriginalSupply.facts primes core bal
  have no257 (p : ℕ) (hp : p∈T) : ¬257∣p+1 := by
    intro dv
    have one : 1≤(p+1).factorization 257 :=
      (hz.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp dv
    have bound := Finset.single_le_sum (s:=T) (f:=fun q : ℕ => (q+1).factorization 257)
      (fun _ _ => Nat.zero_le _) hp
    have impossible : 1≤0 := (one.trans bound).trans_eq zero
    exact (by decide : ¬1≤0) impossible
  have closed (p : ℕ) (hp : p∈T) (q : ℕ) (hq : q.Prime) (q2 : q≠2) (dvd : q∣p+1) : q∈T := by
    have q257 : q≠257 := fun eq => no257 p hp (eq ▸ dvd)
    have qP := shift q hq q2 (by simpa using q257) p (sub hp) dvd
    obtain ⟨pP,b,bP,bd,walk⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨qP,b,bP,bd,walk.tail ⟨pP,qP,dvd⟩⟩
  refine ⟨?_,closed,?_,?_⟩
  · intro p hp
    have pp := (hP p (sub hp)).1
    have px := size p hp
    refine ⟨pp,px,?_⟩
    have nonzero : p%3≠0 := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pp).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    by_contra! no
    have dvd : 3∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
    have small := size 3 (closed p hp 3 (by decide) (by decide) dvd)
    omega
  · intro q hq p hp
    exact simple q (hP q (sub hq)).1 (hP q (sub hq)).2.1 (outside (sub hq)) p (sub hp)
  · intro q hq p hp r hr
    exact own q (hP q (sub hq)).1 (hP q (sub hq)).2.1 (outside (sub hq)) p (sub hp) r (sub hr)

/-- Every nontrivial negative-Möbius divisor label spends a copy of 257 in its actual shifts. -/
theorem odd_pays {m e : ℕ} {P : Finset ℕ} (odd : Odd m)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (seed : (2^(8*m)+1).factorization 257=1) :
    ∀d∈m.divisors.erase 1, moebius (radical d) = -1 → 0<charge P d := by
  intro d hd sign
  by_contra! notPos
  have zero : charge P d=0 := by omega
  let v := d/radical d
  let X : ℕ := 256^v
  let T := vertices P d
  have dm := Nat.dvd_of_mem_divisors (mem_of_mem_erase hd)
  have dp := Nat.pos_of_mem_divisors (mem_of_mem_erase hd)
  have fact : v*radical d=d := Nat.div_mul_cancel radical_dvd_self
  have vd : v∣d := ⟨radical d,fact.symm⟩
  have vp : 0<v := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no,zero_mul] at fact
    omega
  have xp : 256≤X := Nat.le_self_pow vp.ne' 256
  have rem : v%3≠0 := fun h => no_three odd hP bal ((Nat.dvd_of_mod_eq_zero h).trans (vd.trans dm))
  obtain ⟨lo,hi⟩ := uncharged_odd_window odd hP bal seed hd sign zero
  change 1+1/(X:ℚ)-3*(1/(X:ℚ))^5 ≤ mass P d at lo
  change mass P d < 1+1/(X:ℚ) at hi
  rw [mass_product hP] at lo hi
  obtain ⟨label,closed,simple,own⟩ := local_forest hP bal zero (by omega : 3≤X) hi
  by_cases one : v=1
  · have base : X=256 := by simp [X,one]
    apply SquarefreeOddMobiusFibre.impossible_of_closed (T:=T)
      (fun p hp => by simpa only [base] using label p hp) closed own
    rw [show (1+1/256-3/256^5:ℚ) = 1+1/256-3*(1/256)^5 by norm_num]
    simpa only [base,Nat.cast_ofNat] using lo
  · obtain ⟨p,hp,pv⟩ := Nat.exists_prime_and_dvd one
    have lower := (label_minFac odd hP bal hd).trans
      (Nat.minFac_le_of_dvd hp.two_le (pv.trans vd))
    have big : 5≤v := lower.trans (Nat.le_of_dvd vp pv)
    have huge : 15015<X := by
      have bound := Nat.pow_le_pow_right (n:=256) (by decide) big
      dsimp [X]
      omega
    have data : CanonicalPremerge.Data T v := by
      refine ⟨?_,closed,simple,own⟩
      intro p hp
      obtain ⟨pPrime,px,res⟩ := label p hp
      exact ⟨pPrime,huge.trans px,px,res⟩
    apply CanonicalPremerge.nonsquarefree_impossible data big rem
    · simpa only [X,Nat.cast_pow,Nat.cast_ofNat] using lo
    · simpa only [X,Nat.cast_pow,Nat.cast_ofNat] using hi

/-- The binary exponent has at most `e` divisor labels in the original 257 balance. -/
theorem divisor_count_from_balance {m e : ℕ} {P : Finset ℕ} (odd : Odd m) (he : 0<e)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (seed : (2^(8*m)+1).factorization 257=1) : m.divisors.card≤e :=
  tau_of_odd_obstruction odd he hP bal seed (odd_pays odd hP bal seed)

#print axioms divisor_count_from_balance
#print axioms odd_pays
end Fixed257ActualDivisorCount
