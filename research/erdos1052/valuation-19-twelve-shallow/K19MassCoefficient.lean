import K19SparseMass

/-! Replace a sequence of rounded multiplications by an upper coefficient
that works for every starting value at least the common scale. -/
namespace K19Coefficient
open JointListKernel
def join (a b : Nat) := a*b/scale+1
def coeff (a b : Nat) := scale*a/b+2
private theorem sc : 0<scale := by decide
private theorem ceil_bound {d : Nat} (pos : 0<d) (n : Nat) : n ≤ (n/d+1)*d := by
  have h := Nat.mod_lt n pos
  have eq := Nat.mod_add_div n d
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (n/d) d]
  omega

theorem bump_bound (n a b : Nat) (base : scale≤n) (pos : 0<b) :
    bump n a b*scale≤n*coeff a b := by
  have h := Nat.mul_le_mul_right scale (Nat.div_mul_le_self (n*a) b)
  have k := Nat.mul_le_mul_left n (ceil_bound pos (scale*a))
  have cross : (n*a/b*scale)*b ≤ (n*(scale*a/b+1))*b := by
    calc
      _ = (n*a/b*b)*scale := by ac_rfl
      _ ≤ (n*a)*scale := h
      _ = n*(scale*a) := by ac_rfl
      _ ≤ n*((scale*a/b+1)*b) := k
      _ = _ := by ac_rfl
  have same := Nat.le_of_mul_le_mul_right cross pos
  simp only [bump,coeff,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one] at same ⊢
  omega

theorem combine {x y z a b : Nat} (left : x*scale≤y*a) (right : y*scale≤z*b) :
    x*scale≤z*join a b := by
  refine Nat.le_of_mul_le_mul_right (c:=scale) ?_ sc
  calc
    _ ≤ (y*a)*scale := Nat.mul_le_mul_right _ left
    _ = y*scale*a := by ac_rfl
    _ ≤ z*b*a := Nat.mul_le_mul_right _ right
    _ = z*(a*b) := by ac_rfl
    _ ≤ z*((a*b/scale+1)*scale) := Nat.mul_le_mul_left _ (ceil_bound sc _)
    _ = _ := by unfold join; ac_rfl

theorem grows (n a b : Nat) (pos : 0<b) (more : b≤a) : n≤bump n a b := by
  have h := (Nat.le_div_iff_mul_le pos).mpr (Nat.mul_le_mul_left n more)
  unfold bump
  omega

def rowCoeff (t p : Nat) := join (coeff (t+1) (t-1)) (coeff (max 1 p+1) (max 1 p))

theorem row_bound (t p n : Nat) (ht : 2≤t) (hn : scale≤n) :
    bump (bump n (max 1 p+1) (max 1 p)) (t+1) (t-1)*scale ≤ n*rowCoeff t p := by
  have pos : 0<max 1 p := by omega
  exact combine (bump_bound _ _ _ (Nat.le_trans hn (grows _ _ _ pos (by omega))) (by omega))
    (bump_bound n _ _ hn pos)

#print axioms row_bound
end K19Coefficient
