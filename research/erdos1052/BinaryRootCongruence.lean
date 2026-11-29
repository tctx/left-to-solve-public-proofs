import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.FieldTheory.Finite.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace BinaryRootCongruence

private theorem unsquare {G : Type*} [Monoid G] (x : G) {k : ℕ}
    (h : orderOf (x^2) = 2*k) : orderOf x = 4*k := by
  rw [orderOf_pow' x (by decide : 2 ≠ 0)] at h
  have dv := Nat.gcd_dvd_right (orderOf x) 2
  have possibilities := (Nat.dvd_prime Nat.prime_two).mp dv
  rcases possibilities with one | two
  · rw [one,Nat.div_one] at h
    have even : 2 ∣ orderOf x := ⟨k,h⟩
    rw [Nat.gcd_eq_right even] at one
    contradiction
  · have even := Nat.gcd_dvd_left (orderOf x) 2
    rw [two] at h even
    omega

/-- Every odd prime of the exact 256-order layer 2d is 1 modulo 32d. -/
theorem root_congruence {p d : ℕ} (hp : p.Prime) (odd : p ≠ 2)
    (layer : orderOf (256 : ZMod p) = 2*d) : 32*d ∣ p-1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h16 := unsquare (16 : ZMod p) (k:=d) (by norm_num; exact layer)
  have h4 := unsquare (4 : ZMod p) (k:=2*d) (by convert h16 using 1 <;> ring)
  have h2 := unsquare (2 : ZMod p) (k:=4*d) (by convert h4 using 1 <;> ring)
  have nz : (2 : ZMod p) ≠ 0 := by
    intro z
    have z' : ((2:ℕ):ZMod p) = 0 := by simpa using z
    exact odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp z'))
  have first := ZMod.orderOf_dvd_card_sub_one nz
  rw [h2] at first
  have eight : 8 ∣ p-1 := (show 8 ∣ 4*(4*d) by exact ⟨2*d, by ring⟩).trans first
  have mod8 : p%8=1 := by have := hp.two_le; omega
  obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_two_iff odd).mpr (Or.inl mod8)
  have rr : r ≠ 0 := by rintro rfl; simp at hr; exact nz hr
  have lift := unsquare r (k:=8*d) (by rw [sq,← hr,h2]; ring)
  have final := ZMod.orderOf_dvd_card_sub_one rr
  rw [lift] at final
  convert final using 1 <;> ring

#print axioms root_congruence
end BinaryRootCongruence
