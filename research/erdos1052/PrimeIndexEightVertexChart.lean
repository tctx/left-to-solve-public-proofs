import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Explicit odd parts in the eight shifts from the first binary quotient. -/
namespace PrimeIndexEightVertexChart
set_option maxHeartbeats 1200000

def node (y u j : ℕ) := if j<8 then 1+2^(8-j)*u else y
def width (j : ℕ) := if j<7 then 1 else 9

theorem chart {t f y : ℕ} (ht : 3≤t)
    (fy : 257*y=256^t+1) (ff : 257*f=256^(t+2)+1) :
    ∃u : ℕ, node y u 0=f ∧ node y u 8=y ∧
    (∀j<8,1<node y u (j+1)) ∧ (∀j<8,Odd (node y u (j+1))) ∧
    (∀j<8,node y u j+1=2^(width j)*node y u (j+1)) ∧
    (∀j<8,2^j*(node y u j-1)=f-1) := by
  have bound := Nat.pow_le_pow_right (show 0<256 by decide) ht
  have ybig : 1<y := by norm_num at bound; omega
  have dy : 2∣256^t := (show 2∣256 by decide).trans (dvd_pow_self _ (by omega : t≠0))
  have oy : Odd y := Nat.odd_iff.mpr (by omega)
  rw [pow_add] at ff
  norm_num at ff
  let u := 256*y-1
  have up : 0<u := by dsimp [u]; omega
  have yu : u+1=256*y := by dsimp [u]; omega
  clear_value u
  have root : f=1+256*u := by omega
  refine ⟨u,by simpa [node] using root.symm,by simp [node],?_,?_,?_,?_⟩
  · intro j hj
    clear * - hj up ybig
    interval_cases j <;> norm_num [node] <;> omega
  · intro j hj
    clear * - hj oy
    interval_cases j <;> norm_num [node,Nat.odd_iff] at oy ⊢ <;> omega
  · intro j hj
    clear * - hj yu
    interval_cases j <;> norm_num [node,width] <;> omega
  · intro j hj
    clear * - hj root
    interval_cases j <;> norm_num [node] <;> omega

#print axioms chart
end PrimeIndexEightVertexChart
