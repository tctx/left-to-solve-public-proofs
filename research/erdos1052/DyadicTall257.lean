import Std

/-! The dyadic-exponent sources taller than the square of their odd base
which can supply 257 are sharply restricted. -/
namespace DyadicTall257

private theorem fixed : ∀r : Fin 257, (r.val^256)%257=0 ∨ (r.val^256)%257=1 := by decide +kernel

private theorem stable (q j : Nat) :
    q^(2^(8+j)) % 257=0 ∨ q^(2^(8+j)) % 257=1 := by
  induction j with
  | zero =>
    change q^256 % 257=0 ∨ q^256 % 257=1
    rw [Nat.pow_mod q 256 257]
    exact fixed ⟨q%257,Nat.mod_lt _ (by decide)⟩
  | succ j ih =>
    rw [show 8+j.succ=(8+j)+1 by omega,Nat.pow_succ,Nat.pow_mul,Nat.pow_two,Nat.mul_mod]
    rcases ih with h|h <;> simp [h]

private theorem small : ∀q : Fin 12, ∀s : Fin 8,
    q.val%2=1 → 3≤q.val → q.val^2<2^s.val → 257 ∣ q.val^(2^s.val)+1 →
    (q.val=3 ∨ q.val=5 ∨ q.val=7) ∧ s.val=7 := by decide +kernel

theorem classify {q s : Nat} (odd : q%2=1) (base : 3≤q)
    (tall : q^2<2^s) (supply : 257 ∣ q^(2^s)+1) :
    (q=3 ∨ q=5 ∨ q=7) ∧ s=7 := by
  have smallExp : s<8 := by
    apply Nat.lt_of_not_ge
    intro ge
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 8≤s by omega)
    have eq := Nat.mod_eq_zero_of_dvd supply
    rw [Nat.add_mod] at eq
    rcases stable q j with h|h <;> simp [h] at eq
  have cap := Nat.pow_le_pow_right (n:=2) (by decide) (show s≤7 by omega)
  have sm : q<12 := by
    apply Nat.lt_of_not_ge
    intro hi
    have sq := Nat.mul_self_le_mul_self (show 12≤q by omega)
    rw [Nat.pow_two] at tall
    omega
  exact small ⟨q,sm⟩ ⟨s,smallExp⟩ odd base tall supply

theorem valuation_one {q s : Nat} (odd : q%2=1) (base : 3≤q)
    (tall : q^2<2^s) (supply : 257 ∣ q^(2^s)+1) :
    ¬257^2 ∣ q^(2^s)+1 := by
  obtain ⟨opts,rfl⟩ := classify odd base tall supply
  rcases opts with rfl|rfl|rfl <;> decide +kernel

theorem exact_sources {q s : Nat} (odd : q%2=1) (base : 3≤q) (tall : q^2<2^s) :
    (257 ∣ q^(2^s)+1) ↔ (q=3 ∨ q=5 ∨ q=7) ∧ s=7 := by
  constructor
  · exact classify odd base tall
  · rintro ⟨opts,rfl⟩
    rcases opts with rfl|rfl|rfl <;> decide +kernel

theorem fifth_power {q s : Nat} (odd : q%2=1) (base : 3≤q) (tall : q^5<2^s) :
    ¬257 ∣ q^(2^s)+1 := by
  intro supply
  have sq := Nat.pow_le_pow_right (n:=q) (by omega) (show 2≤5 by decide)
  obtain ⟨opts,rfl⟩ := classify odd base (Nat.lt_of_le_of_lt sq tall) supply
  rcases opts with rfl|rfl|rfl <;> contradiction

#print axioms exact_sources
#print axioms fifth_power
#print axioms classify
#print axioms valuation_one
end DyadicTall257
