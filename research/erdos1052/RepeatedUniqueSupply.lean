import RepeatedWeightedDigit

/-! A single least-charge root fixes the actual first digit of its child product. -/
namespace RepeatedUniqueSupply
open Finset BinaryFibreFactorization UniqueFactorizationMonoid

theorem digit {k d p : ℕ} (odd : Odd d) (hd : 0<d) (R : Finset ℕ) (hp : p∈R)
    (c U : ℕ→ℕ) (positive : 0<c p) (least : ∀q∈R,c p≤c q)
    (only : ∀q∈R,c q=c p → q=p)
    (form : ∀q∈R,q+1=2*257^(c q)*U q)
    (source : fibre (257^(2^k)) d=∏q∈R,q) (unit : ¬257∣U p) :
    c p = 2^k*(d/radical d) ∧ (U p≡128 [MOD 257] ∨ U p≡129 [MOD 257]) := by
  classical
  have weight : RepeatedWeightedDigit.weight R c U (c p)=(U p:ℤ) := by
    unfold RepeatedWeightedDigit.weight
    rw [sum_eq_single p]
    · simp
    · intro q hq ne
      exact if_neg (fun h=>ne (only q hq h))
    · exact fun h=>False.elim (h hp)
  have h := RepeatedWeightedDigit.residue_classes odd hd R c U positive least form source
  dsimp only at h
  rw [weight] at h
  rcases h with early|pos|neg
  · exfalso
    apply unit
    exact_mod_cast (Int.dvd_of_emod_eq_zero early.2)
  · refine ⟨pos.1,Or.inl ?_⟩
    change U p%257=128
    exact_mod_cast pos.2.1
  · refine ⟨neg.1,Or.inr ?_⟩
    change U p%257=129
    exact_mod_cast neg.2.1
#print axioms digit
end RepeatedUniqueSupply
