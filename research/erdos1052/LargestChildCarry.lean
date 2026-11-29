import Mathlib

/-!
# A binary exponent along a path of ordinary factors

If the binary numerator dominates the odd carry, descending through one
ordinary shift preserves a representation with bounded carry. The odd
factor h absorbs both the 257-charge and all sibling primes.
-/
namespace LargestChildCarry

theorem descend {p M D N b h q : ℕ}
    (state : M*p=2^N+D) (edge : p+1=2^b*h*q) (bpos : 0<b)
    (carry : 0<D) (bound : D≤M) (large : 2*M<2^N)
    (oddM : Odd M) (oddH : Odd h) (oddQ : Odd q) :
    ∃ d : ℕ, 0<d ∧ Odd d ∧ d≤M*h ∧ 2^b*d=D+M ∧
      b<N ∧ (M*h)*q=2^(N-b)+d := by
  have total : 2^b*(M*h*q)=2^N+(D+M) := by
    calc
      _ = M*(p+1) := by rw [edge]; ring
      _ = _ := by rw [Nat.mul_add,state]; omega
  have high : b<N := by
    by_contra! low
    have dv : 2^N ∣ 2^b*(M*h*q) :=
      dvd_mul_of_dvd_left (pow_dvd_pow 2 low) _
    rw [total] at dv
    have rest : 2^N∣D+M := (Nat.dvd_add_right (dvd_refl _)).mp dv
    have := Nat.le_of_dvd (by omega : 0<D+M) rest
    omega
  have eq : 2^N=2^b*2^(N-b) := by rw [←pow_add]; congr 1; omega
  have dv : 2^b∣D+M := by
    have left : 2^b∣2^N := pow_dvd_pow 2 high.le
    exact (Nat.dvd_add_right left).mp (total ▸ dvd_mul_right _ _)
  obtain ⟨d,dd⟩ := dv
  have part : M*h*q=2^(N-b)+d := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0<(2:ℕ)) b)
    rw [total,eq,dd,Nat.mul_add]
  have oddSum := (oddM.mul oddH).mul oddQ
  rw [part] at oddSum
  have ev : Even (2^(N-b)) := even_two.pow_of_ne_zero (by omega)
  have od : Odd d := (Nat.odd_add'.mp oddSum).mpr ev
  have tw : 2≤(2:ℕ)^b := by simpa using Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤b by omega)
  have mid := Nat.mul_le_mul_right d tw
  have posH := oddH.pos
  have hm : M≤M*h := Nat.le_mul_of_pos_right M posH
  exact ⟨d,od.pos,od,by omega,dd.symm,high,part⟩

#print axioms descend
end LargestChildCarry
