import DyadicTall257

namespace DyadicPart257

/-- A supplier exponent has dyadic factor at most 128, whatever its cofactor. -/
theorem dyadic_bound {q s m : Nat} (positive : 0<m) (supply : 257 ∣ q^(2^s*m)+1) : s<8 := by
  apply Nat.lt_of_not_ge
  intro large
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le large
  have eq := Nat.mod_eq_zero_of_dvd supply
  rw [Nat.add_mod,Nat.pow_mul,Nat.pow_mod (q^_) m 257] at eq
  rcases DyadicTall257.stable q j with zero|one
  · simp [zero,Nat.zero_pow positive] at eq
  · simp [one] at eq

theorem cofactor_growth {q s m b : Nat} (positive : 0<m)
    (supply : 257 ∣ q^(2^s*m)+1) (tall : q^b<2^s*m) : q^b<128*m := by
  have le : s≤7 := by have := dyadic_bound positive supply; omega
  exact Nat.lt_of_lt_of_le tall (Nat.mul_le_mul_right m (Nat.pow_le_pow_right (n:=2) (by decide) le))

#print axioms dyadic_bound
#print axioms cofactor_growth
end DyadicPart257
