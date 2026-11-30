import MovingPrimeFibres
import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Prime labels satisfying the moving-source collision can evade any
specified finite family of fixed odd-prime dyadic tests at every source. -/
namespace MovingPrimeSeparation
open Finset BinaryFibreFactorization

theorem growing_source_prime (k : ℕ) :
    ∃p : ℕ,p.Prime ∧ p≠2 ∧ 2^(k+1)<p ∧ p∣257^(2^k)+1 := by
  let X := (257:ℕ)^(2^k)
  have big : 257≤X := Nat.le_self_pow (by positivity) 257
  have mod4 : X%4=1 := by
    have b : (257:ℕ)≡1 [MOD 4] := by decide
    change 257^(2^k)%4=1
    simpa only [Nat.ModEq,one_pow,show (1:ℕ)%4=1 by decide] using b.pow (2^k)
  let H := (X+1)/2
  have positive : 1<H := by dsimp [H]; omega
  have eq : X+1=2*H := by dsimp [H]; omega
  let p := H.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have dv : p∣H := Nat.minFac_dvd _
  have p2 : p≠2 := by intro v; rw [v] at dv; omega
  have src : p∣X+1 := by rw [eq]; exact dv.mul_left 2
  obtain ⟨t,pos⟩ := Nat.pow_pow_add_primeFactors_one_lt hp p2 src
  have tt : 0<t := by
    by_contra! hz
    have := hp.two_le
    rw [show t=0 by omega,zero_mul] at pos
    omega
  have low : 2^(k+1)≤t*2^(k+1) := Nat.le_mul_of_pos_left _ tt
  exact ⟨p,hp,p2,by omega,src⟩

theorem indices {p M : ℕ} (prime : p.Prime) (big : M<p) (pos : 0<M) (B : ℕ) :
    ∃l : ℕ,l.Prime ∧ B<l ∧ l≡1 [MOD M] ∧ p∣l+1 := by
  have pp := prime.pos
  have nd : ¬p∣M := fun h=>big.not_ge (Nat.le_of_dvd pos h)
  have cop : M.Coprime p := (prime.coprime_iff_not_dvd.mpr nd).symm
  let crt := Nat.chineseRemainder cop 1 (p-1)
  have a : crt.val.Coprime M := Nat.coprime_of_mul_modEq_one 1 (by simpa using crt.property.1)
  have nz : ¬p∣crt.val := by
    intro h
    have r := crt.property.2
    change crt.val%p=(p-1)%p at r
    rw [Nat.mod_eq_zero_of_dvd h,Nat.mod_eq_of_lt (by omega)] at r
    have := prime.two_le
    omega
  have b : crt.val.Coprime p := (prime.coprime_iff_not_dvd.mpr nz).symm
  obtain ⟨l,gt,lp,cl⟩ := Nat.forall_exists_prime_gt_and_modEq B (Nat.mul_ne_zero pos.ne' pp.ne') (a.mul_right b)
  have one := (cl.of_dvd (dvd_mul_right M p)).trans crt.property.1
  have minus := (cl.of_dvd (dvd_mul_left p M)).trans crt.property.2
  have z : l+1≡0 [MOD p] := by
    have h := minus.add_right 1
    rw [show p-1+1=p by omega] at h
    exact h.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
  exact ⟨l,lp,gt,one,Nat.modEq_zero_iff_dvd.mp z⟩

theorem separate (S : Finset ℕ) (pr : ∀q∈S,q.Prime ∧ q≠2) (K B : ℕ) :
    ∃k p l : ℕ,K≤k ∧ p.Prime ∧ p≠2 ∧ p∣257^(2^k)+1 ∧ l.Prime ∧
      B<l ∧ 257^(2^k)+1<l ∧ p∣l+1 ∧ ∀q∈S,∀x j : ℕ,¬q∣(fibre x l-1)+2^j := by
  let M := ∏q∈S,(q*(q-1))
  have positive : 0<M := Finset.prod_pos (fun q h=>by
    have two := (pr q h).1.two_le
    exact Nat.mul_pos (by omega) (by omega))
  let k := max K M
  obtain ⟨p,pp,p2,grows,src⟩ := growing_source_prime k
  have kp : M<p := by
    have lt := Nat.lt_two_pow_self (n:=k+1)
    have lim : M≤k := le_max_right _ _
    omega
  obtain ⟨l,lp,more,congr,pay⟩ := indices pp kp positive (max (max B 2) (257^(2^k)+1))
  have lb : B<l := ((le_max_left B 2).trans (le_max_left ..)).trans_lt more
  have l2 : 2<l := ((le_max_right B 2).trans (le_max_left ..)).trans_lt more
  refine ⟨k,p,l,le_max_left ..,pp,p2,src,lp,lb,(le_max_right ..).trans_lt more,pay,?_⟩
  intro q h x j hit
  have fac : q*(q-1)∣M := dvd_prod_of_mem (fun t=>t*(t-1)) h
  have d := (FiniteDyadicTestBarrier.flat (pr q h).1 lp l2 (congr.of_dvd fac) x).symm.dvd'
  have hz := (Nat.dvd_add_iff_right d).mpr hit
  exact (pr q h).2 ((Nat.prime_dvd_prime_iff_eq (pr q h).1 Nat.prime_two).mp ((pr q h).1.dvd_of_dvd_pow hz))

#print axioms separate
end MovingPrimeSeparation
