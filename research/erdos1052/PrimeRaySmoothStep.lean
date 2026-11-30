import PrimeRay1783Cut

/-! Certify a layer of a path whose only ordinary prime factor is the preceding
vertex, allowing arbitrary powers of both 2 and the repeated base 257. -/
namespace PrimeRaySmoothStep
open PrimeRay1783Cut (NoFactor)

def valid (roots : List Nat) (ceiling a k j witness : Nat) : Bool :=
  let y := 2^k*257^j*a-1
  decide (ceiling<y ∨ y∈roots ∨ (1<witness ∧ witness<y ∧ y%witness=0))

theorem step {p a k j ceiling K J : Nat} (roots : List Nat) (w : Nat → Nat → Nat)
    (eq : p+1=2^k*257^j*a) (le : p≤ceiling)
    (kb : ceiling+1<2^K*a) (jb : ceiling+1<257^J*a)
    (ok : ∀x : Fin K,∀y : Fin J,valid roots ceiling a x.val y.val (w x.val y.val)=true)
    (prime : NoFactor p) : p∈roots := by
  have hk : k<K := by
    by_cases h : k<K
    · exact h
    · have h1 := Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt h))
      have h2 := Nat.mul_le_mul_right a (Nat.le_mul_of_pos_right (2^k) (Nat.pow_pos (by decide : 0<257) (n:=j)))
      omega
  have hj : j<J := by
    by_cases h : j<J
    · exact h
    · have h1 := Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide : 0<257) (Nat.le_of_not_gt h))
      have h2 := Nat.mul_le_mul_right a (Nat.le_mul_of_pos_left (257^j) (Nat.pow_pos (by decide : 0<2) (n:=k)))
      omega
  have tested := of_decide_eq_true (ok ⟨k,hk⟩ ⟨j,hj⟩)
  change ceiling<2^k*257^j*a-1 ∨ 2^k*257^j*a-1∈roots ∨ _ at tested
  have eq' : 2^k*257^j*a-1=p := by omega
  simp only [eq'] at tested
  rcases tested with no|yes|⟨lo,lt,dv⟩
  · omega
  · exact yes
  · exact False.elim (prime _ lo lt dv)
#print axioms step
end PrimeRaySmoothStep
