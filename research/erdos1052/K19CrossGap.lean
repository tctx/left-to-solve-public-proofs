import Std

namespace K19CrossGap

def distance (x y : Nat) := x-y+(y-x)

theorem separated {g x y : Nat} (hx : g∣x) (hy : g∣y) (ne : x≠y) :
    g≤distance x y := by
  unfold distance
  by_cases lt : x<y
  · have h := Nat.le_of_dvd (show 0<y-x by omega) (Nat.dvd_sub hy hx)
    omega
  · have h := Nat.le_of_dvd (show 0<x-y by omega) (Nat.dvd_sub hx hy)
    omega

/-- Clearing denominators in m/n versus b^d/c^h gives a nonzero multiple
of b^min(d,t) if b^t divides m and the denominator n is not divisible by c. -/
theorem gap {b c d h m n t : Nat}
    (cop : c.Coprime b) (hpos : 0<h) (ordinary : ¬c∣n) (weighted : b^t∣m) :
    b^(min d t) ≤ distance (m*c^h) (n*b^d) := by
  have cd : c∣c^h := by simpa only [Nat.pow_one] using Nat.pow_dvd_pow c (show 1≤h by omega)
  apply separated
  · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow b (Nat.min_le_right d t)) weighted) _
  · exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow b (Nat.min_le_left d t)) _
  · intro eq
    apply ordinary
    apply (cop.pow_right d).dvd_of_dvd_mul_right
    rw [←eq]
    exact Nat.dvd_mul_left_of_dvd cd m

theorem both {d l m n u v s t : Nat} (hd : 0<d) (hl : 0<l)
    (ordinaryN : ¬2∣n) (ordinaryV : ¬257∣v) (w : 257^s∣m) (z : 2^t∣u) :
    257^(min d s)≤distance (m*2^l) (n*257^d) ∧
    2^(min (l+1) t)≤distance (u*257^d) (v*2^(l+1)) :=
  ⟨gap (by decide : Nat.Coprime 2 257) hl ordinaryN w,
   gap (by decide : Nat.Coprime 257 2) hd ordinaryV z⟩
#print axioms gap
#print axioms both
end K19CrossGap
