import PrimeRayDepthThree
import PrimeRay1783Escape
import JointClosedCut

/-! On a unary ray through 1783, every finite part beginning at the third
successor changes the Euler product by a factor below 1 + 2^-166. -/
namespace PrimeRayDepthThree
open JointClosedCut OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def segmentMass (p : ℕ → ℕ) (s : ℕ) : ℕ → ℚ
  | 0 => 1
  | n+1 => mass (p s) * segmentMass p (s+1) n

theorem segment_le (p : ℕ → ℕ) (large : ∀s,2≤p s)
    (grow : ∀s,2*p s≤p (s+1)+1) (s n : ℕ) : segmentMass p s n ≤ B (p s) := by
  induction n generalizing s with
  | zero =>
    change 1≤B (p s)
    exact le_trans (by exact le_add_of_nonneg_right (by positivity) : (1:ℚ) ≤ mass (p s)) (one_add_le_B (large s))
  | succ n ih =>
    exact (mul_le_mul_of_nonneg_left (ih (s+1)) (by dsimp [mass]; positivity)).trans
      (B_step (large s) (grow s))

theorem small_tail (p b : ℕ → ℕ) (root : p 0=1783) (pr : ∀i,(p i).Prime)
    (positive : ∀i,0 < b i) (step : ∀i,p (i+1)+1=2^(b i)*p i) (n : ℕ) :
    segmentMass p 3 n < 1+1/(2:ℚ)^166 := by
  have grow (i : ℕ) : 2*p i ≤ p (i+1)+1 := by
    rw [step i]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) (positive i) : 2^1 ≤ 2^(b i))
  have inc (i : ℕ) : p i≤p (i+1) := by have := grow i; have := (pr i).two_le; omega
  have hi : escape ≤ p 3 := escape_in_three (PrimeRay1783Cut.noFactor_of_prime (pr 1))
    (PrimeRay1783Cut.noFactor_of_prime (pr 2)) (PrimeRay1783Cut.noFactor_of_prime (pr 3))
    (inc 1) (inc 2) (by simpa only [root] using step 0) (step 1) (step 2)
  calc
    segmentMass p 3 n ≤ B (p 3) := segment_le p (fun i=>(pr i).two_le) grow 3 n
    _ ≤ B escape := B_anti (by decide) hi
    _ < 1+1/(2:ℚ)^166 := by decide +kernel
#print axioms small_tail
end PrimeRayDepthThree
