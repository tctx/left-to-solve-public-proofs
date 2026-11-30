import RepeatedFibreFirstDigit

/-! Explicit simultaneous residue classes for the unique least-charge supply at valuation nineteen. -/
namespace RepeatedSupplyCRT19

theorem classes {U : ℕ} (dyadic : U≡1 [MOD 2^19])
    (digit : U≡128 [MOD 257] ∨ U≡129 [MOD 257]) :
    U%134742016=25165825 ∨ U%134742016=8388609 := by
  have combine {n : ℕ} (h : U≡n [MOD 257]) (h' : 1≡n [MOD 2^19]) :
      U≡n [MOD (2^19)*257] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp ⟨dyadic.trans h',h⟩
  rcases digit with h|h
  · exact Or.inl (combine (h.trans (by decide : 128≡25165825 [MOD 257])) (by decide))
  · exact Or.inr (combine (h.trans (by decide : 129≡8388609 [MOD 257])) (by decide))

theorem lower {U : ℕ} (dyadic : U≡1 [MOD 2^19])
    (digit : U≡128 [MOD 257] ∨ U≡129 [MOD 257]) : 8388609 ≤ U := by
  have h := classes dyadic digit
  omega

theorem spent_lower {U : ℕ} (dyadic : U≡1 [MOD 2^19])
    (digit : U≡128 [MOD 257] ∨ U≡129 [MOD 257])
    (three : ¬3∣U) (five : ¬5∣U) : 159907841 ≤ U := by
  have h := classes dyadic digit
  by_contra! small
  have options : U=25165825 ∨ U=8388609 ∨ U=143130625 := by omega
  rcases options with rfl|rfl|rfl <;> omega
#print axioms classes
#print axioms spent_lower
end RepeatedSupplyCRT19
