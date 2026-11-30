import Std

/-! An integer upper bound for a product of rounded relative excesses.
The reserve r may be any nonnegative amount fitting into the remaining scale. -/
namespace K19RemainingBudget

theorem reserve (S : Nat) (xs : List Nat) (r : Nat) (fits : r+xs.sum≤S) :
    ((xs.map (fun u=>S+u)).prod)*r ≤ S^(xs.length+1) := by
  induction xs generalizing r with
  | nil => simpa using fits
  | cons u us ih =>
    have fit' : (r+u)+us.sum≤S := by simpa [Nat.add_assoc] using fits
    have small : r≤S := by omega
    have step : (S+u)*r ≤ S*(r+u) := by
      rw [Nat.add_mul,Nat.mul_add]
      exact Nat.add_le_add_left (by simpa only [Nat.mul_comm S u] using Nat.mul_le_mul_left u small) _
    let prod := (us.map (fun a=>S+a)).prod
    change ((S+u)*prod)*r ≤ _
    calc
      _ = prod*((S+u)*r) := by ac_rfl
      _ ≤ prod*(S*(r+u)) := Nat.mul_le_mul_left prod step
      _ = (prod*(r+u))*S := by ac_rfl
      _ ≤ S^(us.length+1)*S := Nat.mul_le_mul_right S (ih (r+u) fit')
      _ = _ := by rw [←Nat.pow_succ]; rfl

theorem remaining (S : Nat) (xs : List Nat) (fits : xs.sum≤S) :
    (xs.map (fun u=>S+u)).prod*(S-xs.sum) ≤ S^(xs.length+1) :=
  reserve S xs (S-xs.sum) (by omega)

#print axioms remaining
end K19RemainingBudget
