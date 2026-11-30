import RepeatedFibreFirstDigit

/-! With exactly one root outside the negative residue class, its own child
product equals one modulo 257. -/
namespace RepeatedSingleUncharged
open Finset BinaryFibreFactorization

theorem near_one {k d p u : ℕ} (odd : Odd d) (R : Finset ℕ) (hp : p∈R)
    (same : fibre (257^(2^k)) d=∏q∈R,q)
    (charged : ∀q∈R,q≠p → 257∣q+1)
    (free : ¬257∣p+1) (shape : p+1=2*u) :
    Even (R.erase p).card ∧ u ≡ 1 [MOD 257] := by
  classical
  letI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  have nonzero : (2:ℕ)^k≠0 := by positivity
  have z : (257:ZMod 257)=0 := by decide +kernel
  have big : 1<(257:ℕ)^(2^k) := Nat.one_lt_pow nonzero (by decide)
  have h := RepeatedFibreFirstDigit.linear (A:=ZMod 257) big
    (by simp [Nat.cast_pow,z,nonzero]) odd
  have one : ((∏q∈R,q:ℕ):ZMod 257)=1 := by
    simpa [same,Nat.cast_pow,z,nonzero] using h
  have neg (q) (hq:q∈R.erase p) : (q:ZMod 257)= -1 := by
    have dvd := charged q (mem_erase.mp hq).2 (mem_erase.mp hq).1
    have eq := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
    push_cast at eq
    linear_combination eq
  rw [←prod_erase_mul _ _ hp,Nat.cast_mul,Nat.cast_prod,
      Finset.prod_congr rfl neg,prod_const] at one
  have yes : Even (R.erase p).card := by
    rcases Nat.even_or_odd (R.erase p).card with good|bad
    · exact good
    · rw [bad.neg_one_pow] at one
      exfalso
      apply free
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      linear_combination -one
  refine ⟨yes,?_⟩
  rw [yes.neg_one_pow,one_mul] at one
  have eq := congrArg (Nat.castRingHom (ZMod 257)) shape
  rw [map_add,map_one,map_mul] at eq
  change (p:ZMod 257)+1=2*(u:ZMod 257) at eq
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have unit : (2:ZMod 257)≠0 := by decide
  push_cast
  apply mul_left_cancel₀ unit
  linear_combination one-eq
#print axioms near_one

theorem child_product {k d p u : ℕ} (odd : Odd d) (R : Finset ℕ) (hp : p∈R)
    (same : fibre (257^(2^k)) d=∏q∈R,q)
    (charged : ∀q∈R,q≠p → 257∣q+1)
    (free : ¬257∣p+1) (shape : p+1=2*u) (ordinary : 1<p) (uo : Odd u) : 515≤u := by
  have h := (near_one odd R hp same charged free shape).2
  change u%257=1%257 at h
  obtain ⟨w,hw⟩ := uo
  omega
#print axioms child_product
end RepeatedSingleUncharged
