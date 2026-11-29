import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
namespace Fixed257Gap
open Finset
/-- Separation of the ordinary mass from 2 forces a small dyadic or
repeated prime power. -/
theorem one_small {X Y U V K : ℕ} (pos : 0<V) (hk : 0<K)
    (bal : (X+1)*(Y+1)*U=2*X*Y*V) (gap : K*U≤(2*K-1)*V) :
    X<4*K ∨ Y<4*K := by
  by_contra! h
  have cross : 2*K*X*Y ≤ (2*K-1)*(X+1)*(Y+1) := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ = K*((X+1)*(Y+1)*U) := by rw [bal]; ring
      _ = (X+1)*(Y+1)*(K*U) := by ring
      _ ≤ (X+1)*(Y+1)*((2*K-1)*V) := Nat.mul_le_mul_left _ gap
      _ = _ := by ring
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le h.1
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le h.2
  obtain ⟨k,hk'⟩ := Nat.exists_eq_add_of_le hk
  rw [hx,hy,hk'] at cross
  rw [show 2*(1+k)-1=1+2*k by omega] at cross
  nlinarith only [cross, Nat.zero_le (x*y), Nat.zero_le (k*x), Nat.zero_le (k*y), Nat.zero_le (k*k), Nat.zero_le k, Nat.zero_le x,Nat.zero_le y]

/-- A gap for the full forest supplies an odd subproduct containing Y
whose abundancy denominator is at most 4K. -/
theorem denominator {X Y K : ℕ} {P : Finset ℕ} (pr : ∀p∈P,0<p)
    (hy : 0<Y) (outside : Y∉P) (hk : 0<K)
    (bal : (X+1)*(Y+1)*(∏p∈P,(p+1))=2*X*Y*(∏p∈P,p))
    (gap : K*(∏p∈P,(p+1))≤(2*K-1)*(∏p∈P,p)) (hx : 0<X) :
    ∃ (Q : Finset ℕ) (A D : ℕ), Y∈Q ∧ Q⊆insert Y P ∧ 0<A ∧ 0<D ∧ D≤4*K ∧
      D*(∏q∈Q,(q+1))=A*(∏q∈Q,q) := by
  classical
  rcases one_small (Finset.prod_pos pr) hk bal gap with sx | sy
  · refine ⟨insert Y P,2*X,X+1,mem_insert_self _ _,Subset.rfl,by omega,by omega,by omega,?_⟩
    simp only [prod_insert outside]
    simpa only [Nat.mul_assoc] using bal
  · exact ⟨{Y},Y+1,Y,by simp,by simp,by omega,hy,by omega,by simp [Nat.mul_comm]⟩
#print axioms denominator
end Fixed257Gap
