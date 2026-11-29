import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

namespace SourceCut223

/-- Exact contribution of the three mandatory groups placed on one side of the cut. -/
def numerator (x y w : Bool) (p q r : ℕ) := (if x then p else 1)*(if y then q else 1)*(if w then r else 1)
def fits (j h v d : ℕ) (x y w : Bool) : Prop :=
  257^j*numerator x y w v 256 32 < 2^h*numerator x y w d 223 31 ∧
  2^h*numerator (!x) (!y) (!w) v 256 32 < 2*257^j*numerator (!x) (!y) (!w) d 223 31

instance (j h v d : ℕ) (x y w : Bool) : Decidable (fits j h v d x y w) := by unfold fits; infer_instance

private def upper (j : ℕ) := 8*j+1+(if 178≤j then 1 else 0)
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

private theorem bracket : ∀ j : Fin 186, 257^j.val < 2^upper j.val ∧ 2^upper j.val≤2*257^j.val := by decide +kernel

private theorem unique_power {h j : ℕ} (small : j<186) (lo : 257^j<2^h) (hi : 2^h<2*257^j) : h=upper j := by
  have ⟨a,b⟩ := bracket ⟨j,small⟩
  change 257^j<2^upper j at a
  change 2^upper j≤2*257^j at b
  by_contra neq
  rcases lt_or_gt_of_ne neq with lt|gt
  · have le := Nat.pow_le_pow_right (by decide : 0<2) (show h+1≤upper j by omega)
    rw [pow_succ] at le
    omega
  · have le := Nat.pow_le_pow_right (by decide : 0<2) (show upper j+1≤h by omega)
    rw [pow_succ] at le
    omega

private theorem noSmall : ∀ j : Fin 44, ∀ x y w : Bool,
    ¬fits j.val (upper j.val) 32 19 x y w := by decide +kernel

private theorem noSmall607 : ∀ j : Fin 186, ∀ x y w : Bool,
    ¬fits j.val (upper j.val) 1024 607 x y w := by decide +kernel

theorem crossing_at_least_44 {h j : ℕ} {x y w : Bool} (lo : 257^j<2^h) (hi : 2^h<2*257^j)
    (balance : fits j h 32 19 x y w) : 44≤j := by
  by_contra! small
  rw [unique_power (by omega) lo hi] at balance
  exact noSmall ⟨j,small⟩ x y w balance

theorem crossing_at_least_186 {h j : ℕ} {x y w : Bool} (lo : 257^j<2^h) (hi : 2^h<2*257^j)
    (balance : fits j h 1024 607 x y w) : 186≤j := by
  by_contra! small
  rw [unique_power small lo hi] at balance
  exact noSmall607 ⟨j,small⟩ x y w balance

#print axioms crossing_at_least_44
#print axioms crossing_at_least_186
end SourceCut223
