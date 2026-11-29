import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace BinaryCyclotomicResidue
open Polynomial

/-- Adjoining an odd prime missing from the cyclotomic index preserves the
value at a square-zero element when its successor is its own inverse. -/
theorem squarefree_eval {R : Type*} [CommRing R] (x : R)
    (nilpotent : x^2=0) (involution : (x+1)*(x+1)=1)
    (t : ℕ) (odd : Odd t) (sf : Squarefree t) :
    (cyclotomic (2*t) R).eval x=x+1 := by
  induction t using induction_on_primes with
  | zero => simp at odd
  | one => simp [cyclotomic_two]
  | prime_mul p t hp ih =>
    obtain ⟨op,ot⟩ := Nat.odd_mul.mp odd
    have cop := Nat.coprime_of_squarefree_mul sf
    have no : ¬p∣2*t := by
      intro dv
      rcases hp.dvd_mul.mp dv with d|d
      · have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d
        subst p
        exact (by decide : (2:ℕ)%2 ≠ 1) (Nat.odd_iff.mp op)
      · exact hp.coprime_iff_not_dvd.mp cop d
    have tp : 0<t := by obtain ⟨r,hr⟩ := ot; omega
    have vanish : x^p=0 := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hp.two_le
      rw [hk,pow_add,nilpotent,zero_mul]
    have prev := ih ot sf.of_mul_right
    have mul := congrArg (Polynomial.eval x) (cyclotomic_expand_eq_cyclotomic_mul hp no R)
    rw [expand_eval,vanish,←coeff_zero_eq_eval_zero,cyclotomic_coeff_zero R (by omega),
      eval_mul,prev] at mul
    rw [show 2*(p*t)=2*t*p by ring]
    calc
      _ = ((cyclotomic (2*t*p) R).eval x)*((x+1)*(x+1)) := by rw [involution,mul_one]
      _ = _ := by rw [←mul_assoc,←mul,one_mul]

/-- The exact residue of the positive integer cyclotomic factor in 256^m+1. -/
theorem phi256_mod512 {t : ℕ} (odd : Odd t) (sf : Squarefree t) :
    ((cyclotomic (2*t) ℤ).eval 256).natAbs ≡ 257 [MOD 512] := by
  have val := squarefree_eval (R:=ZMod 512) 256 (by decide) (by decide) t odd sf
  have mapped := cyclotomic.eval_apply (256:ℤ) (2*t) (Int.castRingHom (ZMod 512))
  change (cyclotomic (2*t) (ZMod 512)).eval 256 =
    (((cyclotomic (2*t) ℤ).eval 256 : ℤ) : ZMod 512) at mapped
  have nn : 0≤(cyclotomic (2*t) ℤ).eval 256 := by
    by_cases ht : t=1
    · simp [ht,cyclotomic_two]
    · obtain ⟨u,hu⟩ := odd
      exact (cyclotomic_pos (by omega : 2<2*t) (256:ℤ)).le
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [← Int.cast_natCast,Int.natAbs_of_nonneg nn,←mapped,val]
  decide

#print axioms squarefree_eval
#print axioms phi256_mod512
end BinaryCyclotomicResidue
