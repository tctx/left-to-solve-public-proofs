import K19RationalGap
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Prime.Basic
namespace K19CrossGap
open Finset
def numerator (S : Finset ℕ) := ∏p∈S,(p+1)
def denominator (S : Finset ℕ) := ∏p∈S,p

theorem ordinary_gap {b c d h t : ℕ} {δ : ℚ} {S : Finset ℕ} (cop : c.Coprime b)
    (pc : Nat.Prime c) (hh : 0<h) (pr : ∀p∈S,p.Prime ∧ p≠c)
    (weighted : b^t∣numerator S)
    (near : |(∏p∈S,((p:ℚ)+1)/p) - (b:ℚ)^d/(c:ℚ)^h|<δ) :
    (b:ℚ)^min d t < δ*((denominator S:ℚ)*(c:ℚ)^h) := by
  classical
  have ordinary : ¬c∣denominator S := by
    intro dv
    obtain ⟨p,hp,hd⟩ := (pc.prime.dvd_finsetProd_iff (fun p : ℕ=>p)).mp dv
    exact (pr p hp).2 ((Nat.prime_dvd_prime_iff_eq pc (pr p hp).1).mp hd).symm
  have pos : 0<denominator S := Finset.prod_pos (fun p hp=>(pr p hp).1.pos)
  rw [Finset.prod_div_distrib] at near
  apply necessary (d:=d) cop pc.pos hh pos ordinary weighted
  simpa only [numerator,denominator,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using near
#print axioms ordinary_gap
end K19CrossGap
