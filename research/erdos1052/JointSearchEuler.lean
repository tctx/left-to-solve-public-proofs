import JointSearchArcs
import JointClosedCut

namespace JointSearch
open Finset JointClosedCut

def euler (S : Finset ℕ) : ℚ := ∏ p∈S, mass p

def cutUpper (T : ℕ) (cap : ℚ) (S : Finset ℕ) : ℚ :=
  euler S * (B T)^S.card * cap

def eulerBounds (T : ℕ) (cap : ℚ) (lo hi : Bool → ℚ) : Bounds :=
  ⟨lo,hi,euler,cutUpper T cap⟩

private theorem euler_nonneg (S : Finset ℕ) : 0 ≤ euler S :=
  prod_nonneg fun _ _ => by unfold mass; positivity

private theorem euler_mono {S U : Finset ℕ} (sub : S ⊆ U) : euler S ≤ euler U :=
  prod_le_prod_of_subset_of_one_le sub (fun _ _ => by unfold mass; positivity)
    (fun p _ _ => le_add_of_nonneg_right (by positivity))

private theorem upper_mono {T : ℕ} {cap : ℚ} {S U : Finset ℕ}
    (hT : 2 ≤ T) (hcap : 0 ≤ cap) (sub : S ⊆ U) :
    cutUpper T cap S ≤ cutUpper T cap U := by
  have unit : 1 ≤ B T := by
    have pos : (0:ℚ) < (T:ℚ)-1 := by apply sub_pos.mpr; exact_mod_cast (show 1<T by omega)
    apply (le_div_iff₀ pos).mpr
    linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul (euler_mono sub)
    (pow_le_pow_right₀ unit (card_le_card sub)) (pow_nonneg (by linarith) _) (euler_nonneg U)) hcap

/-- The side-cut, closure and noncollision hypotheses of the verifier follow
from the original ordinary balance and the equality of sides along edges. -/
def modelOfBalance {T a e : ℕ} {cap : ℚ} {P : Finset ℕ}
    (labels : List ℕ) (kids : ℕ → Finset ℕ)
    (valid : ∀ p, ∀ q∈kids p, q.Prime ∧ q≠2 ∧ q≠257 ∧ q≤p ∧ q∣p+1)
    (hT : 2 ≤ T)
    (smooth : ∀{L : Finset ℕ}, (∀ x∈L,T<x) → (∀ x∈L,∃ k j : ℕ, 1≤k ∧ x+1=2^k*257^j) →
      (∏x∈L, B x) ≤ cap)
    (pp : ∀p∈P,p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (F : Bool → Finset ℕ) (all : ∀ s, F s ⊆ P)
    (disj : ∀ s, Disjoint (F s) (F (!s)))
    (closed : ∀ s p, p∈F s → ∀q∈P, q∣p+1 → q∈F s)
    (lo hi : Bool → ℚ) (window : ∀ s, lo s < euler (F s) ∧ euler (F s) < hi s) :
    Model (arcGraph labels kids) (eulerBounds T cap lo hi) := by
  let X := fun s => (F s).filter fun p => p≤T
  have core (q : ℕ) (pr : q.Prime) (dv : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp (pr.dvd_of_dvd_pow dv))
  obtain ⟨shift,_,uniq,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts pp core bal
  have hcap : 0 ≤ cap := by
    have h := smooth (L:=∅) (by simp) (by simp)
    simpa using (zero_le_one.trans (by simpa using h : (1:ℚ) ≤ cap))
  apply ofArcs labels _ X (fun s => euler (F s))
  · intro s
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (disj s)
  · intro s p hp q hq
    obtain ⟨pf,cut⟩ := mem_filter.mp hp
    obtain ⟨pr,h2,h257,hle,hd⟩ := valid p q hq
    have qp := shift q pr h2 (by simpa using h257) p (all s pf) hd
    exact mem_filter.mpr ⟨closed s p pf q qp hd,hle.trans cut⟩
  · intro s t p hp q hq c hc hd
    obtain ⟨pr,c2,cz,_,cp⟩ := valid p c hc
    exact uniq c pr c2 (by simpa using cz) p (all s (mem_filter.mp hp).1)
      q (all t (mem_filter.mp hq).1) cp (valid q c hd).2.2.2.2
  · exact window
  · intro s K sub
    exact euler_mono (sub.trans (filter_subset _ _))
  · intro s U sub
    exact (JointClosedCut.side_cut hT smooth pp bal (all s) (closed s)).trans (upper_mono hT hcap sub)

#print axioms modelOfBalance
end JointSearch
