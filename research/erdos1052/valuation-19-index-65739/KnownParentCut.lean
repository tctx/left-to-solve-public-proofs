import JointClosedCut

/-! A selected small parent uses up each ordinary prime factor of its shift.
Those vertices are unavailable as roots for paths that cross the cutoff. -/

namespace JointClosedCut
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- Upper bound for a search state with required vertices K and possible vertices Q. -/
theorem known_parent_cut {T a e : ℕ} {cap : ℚ} {P F K Q : Finset ℕ} (hT : 2 ≤ T)
    (smooth : ∀{L : Finset ℕ}, (∀x ∈ L, T < x) →
      (∀x ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ x+1 = 2^k*257^j) → (∏x ∈ L, B x) ≤ cap)
    (pr : ∀p ∈ P, p.Prime ∧ p ≠ 2)
    (bal : (2^a+1)*(1+257^e)*(∏p ∈ P,(p+1))=2^(a+1)*257^e*(∏p ∈ P,p))
    (sub : F ⊆ P) (closed : ∀p ∈ F, ∀q ∈ P, q ∣ p+1 → q ∈ F)
    (forced : K ⊆ F.filter (· ≤ T)) (possible : F.filter (· ≤ T) ⊆ Q) :
    (∏p ∈ F, mass p) ≤ (∏p ∈ Q, mass p)*(B T)^(Q.filter (fun p=>∀q∈K,¬p∣q+1)).card*cap := by
  classical
  have hk : ∀ w : ℕ,w.Prime → w∣257^e → w∈({257}:Finset ℕ) :=
    fun w hw hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hw (by norm_num)).mp
      (hw.dvd_of_dvd_pow hd))
  obtain ⟨supply,_,uniq,_,_,_,_,_⟩ := facts pr hk bal
  have raw := actual_cut hT smooth (P:=F) (fun p hp => pr p (sub hp))
    (fun q pq q2 qz p hp d => closed p hp q (supply q pq q2 qz p (sub hp) d) d)
    (fun q pq q2 qz p hp r hr => uniq q pq q2 qz p (sub hp) r (sub hr))
  let S := F.filter (· ≤ T)
  have roots : S.filter (fun p=>∀q∈S,¬p∣q+1) ⊆ Q.filter (fun p=>∀q∈K,¬p∣q+1) := by
    intro p hp
    have h := mem_filter.mp hp
    exact mem_filter.mpr ⟨possible h.1, fun q hq=> h.2 q (forced hq)⟩
  have bone : 1 ≤ B T := by
    have pos : (0:ℚ)<(T:ℚ)-1 := by apply sub_pos.mpr; exact_mod_cast (show 1<T by omega)
    apply (le_div_iff₀ pos).mpr
    linarith
  have cpos : 0 ≤ cap := by
    have h := smooth (L:=∅) (by simp) (by simp)
    exact zero_le_one.trans (by simpa using h)
  have mmono : (∏p∈S,mass p) ≤ ∏p∈Q,mass p :=
    prod_le_prod_of_subset_of_one_le possible (fun _ _ => by unfold mass; positivity)
      (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  apply raw.trans
  apply mul_le_mul_of_nonneg_right _ cpos
  exact mul_le_mul mmono (pow_le_pow_right₀ bone (card_le_card roots))
    (pow_nonneg (zero_le_one.trans bone) _) (prod_nonneg fun _ _ => by unfold mass; positivity)

end JointClosedCut
#print axioms JointClosedCut.known_parent_cut
