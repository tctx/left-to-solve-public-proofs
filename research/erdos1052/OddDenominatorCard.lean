import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

namespace OddProductCard
open Finset

/-- Each odd factor contributes a separate 2 on the shifted side of the
balance. The odd unshifted product cannot absorb any of these powers. -/
theorem pow_dvd {P : Finset ℕ} {A D : ℕ}
    (odd : ∀ q∈P, Odd q)
    (bal : D*(∏q∈P,(q+1))=A*(∏q∈P,q)) : 2^P.card∣A := by
  have shifted : 2^P.card∣∏q∈P,(q+1) := by
    simpa only [Finset.prod_const] using
      (Finset.prod_dvd_prod_of_dvd (s:=P) (fun _ : ℕ => 2) (fun q => q+1)
        (fun q hq => (odd q hq).add_one.two_dvd))
  have allodd : Odd (∏q∈P,q) :=
    Finset.prod_induction (fun q : ℕ => q) Odd (fun _ _ ha hb => ha.mul hb) odd_one odd
  have both := dvd_mul_of_dvd_right shifted D
  rw [bal] at both
  exact ((Nat.coprime_two_left.mpr allodd).pow_left P.card).dvd_of_dvd_mul_right both

theorem card_le {P : Finset ℕ} {A D : ℕ} (apos : 0<A)
    (odd : ∀ q∈P, Odd q)
    (bal : D*(∏q∈P,(q+1))=A*(∏q∈P,q)) : P.card≤A :=
  (Nat.lt_pow_self (by decide : 1<2)).le.trans
    (Nat.le_of_dvd apos (pow_dvd odd bal))

#print axioms pow_dvd
#print axioms card_le

/-- Natural-number form of Bernoulli's inequality for (3/2)^k. -/
private theorem linear_power (k : ℕ) : 2^k*(k+2)≤2*3^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,pow_succ]
    calc
      _ = 2^k*(2*(k+1+2)) := by ring
      _ ≤ 2^k*(3*(k+2)) := Nat.mul_le_mul_left _ (by omega)
      _ = 3*(2^k*(k+2)) := by ring
      _ ≤ 3*(2*3^k) := Nat.mul_le_mul_left 3 ih
      _ = _ := by ring

/-- The denominators q are odd and at least three. Even when A varies,
the rational abundancy denominator D alone bounds how many factors occur. -/
theorem card_add_two_le {P : Finset ℕ} {A D : ℕ} (apos : 0<A)
    (large : ∀ q∈P, 3≤q) (odd : ∀ q∈P, Odd q)
    (bal : D*(∏q∈P,(q+1))=A*(∏q∈P,q)) : P.card+2≤2*D := by
  let k := P.card
  have pos : 0<∏q∈P,q := Finset.prod_pos fun q hq => by have := large q hq; omega
  have facts : 3^k*(∏q∈P,(q+1))≤4^k*(∏q∈P,q) := by
    have point (q) (hq : q∈P) : 3*(q+1)≤4*q := by have := large q hq; omega
    calc
      _ = ∏ q∈P, 3*(q+1) := by
        rw [Finset.prod_mul_distrib (f := fun _ : ℕ => (3:ℕ)) (g := fun q : ℕ => q+1), Finset.prod_const]
      _ ≤ ∏ q∈P, 4*q := Finset.prod_le_prod (fun q _ => Nat.zero_le (3*(q+1))) point
      _ = _ := by
        rw [Finset.prod_mul_distrib (f := fun _ : ℕ => (4:ℕ)) (g := fun q : ℕ => q), Finset.prod_const]
  have cross : 3^k*A≤4^k*D := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      (3^k*A)*(∏q∈P,q) = 3^k*(D*(∏q∈P,(q+1))) := by rw [mul_assoc,←bal]
      _ = D*(3^k*(∏q∈P,(q+1))) := by ring
      _ ≤ D*(4^k*(∏q∈P,q)) := Nat.mul_le_mul_left D facts
      _ = _ := by ring
  have count : 2^k≤A := Nat.le_of_dvd apos (pow_dvd odd bal)
  have scaled := (Nat.mul_le_mul_left (3^k) count).trans cross
  have four : (4:ℕ)^k=2^k*2^k :=
    (congrArg (fun t : ℕ => t^k) (by decide : (4:ℕ)=2*2)).trans (mul_pow 2 2 k)
  rw [Nat.mul_comm (3^k) (2^k),four,mul_assoc] at scaled
  have positive : 0<2^k := Nat.pow_pos (by decide)
  have three : 3^k≤2^k*D := Nat.le_of_mul_le_mul_left scaled positive
  have res : 2^k*(k+2)≤2^k*(2*D) := calc
    _ ≤ 2*3^k := linear_power k
    _ ≤ 2*(2^k*D) := Nat.mul_le_mul_left 2 three
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left res positive

theorem card_le_twice_denominator {P : Finset ℕ} {A D : ℕ} (apos : 0<A)
    (large : ∀ q∈P, 3≤q) (odd : ∀ q∈P, Odd q)
    (bal : D*(∏q∈P,(q+1))=A*(∏q∈P,q)) : P.card≤2*D := by
  have := card_add_two_le apos large odd bal
  omega

#print axioms card_add_two_le
#print axioms card_le_twice_denominator

end OddProductCard
