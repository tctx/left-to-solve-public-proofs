import JointClosedCut
namespace JointClosedCut
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open private JointClosedCut.fixed_fibre from JointClosedCut
theorem smooth_10000000000000000 {L : Finset ℕ} (large : ∀ x ∈ L,10000000000000000<x)
    (shape : ∀ x ∈ L, ∃ k j : ℕ, 1≤k ∧ x+1=2^k*257^j) :
    (∏ x ∈ L,B x) ≤ (9999999999999999:ℚ)/9999999999999966 := by
  classical
  choose! k j h using shape
  let F (n : ℕ) := L.filter fun x => j x = n
  let R := L.filter fun x => 7 ≤ j x
  have split : (∏ x ∈ L,B x) = (∏ x ∈ F 0,B x)*(∏ x ∈ F 1,B x)*(∏ x ∈ F 2,B x)*(∏ x ∈ F 3,B x)*(∏ x ∈ F 4,B x)*(∏ x ∈ F 5,B x)*(∏ x ∈ F 6,B x)*(∏ x ∈ R,B x) := by
    have bucket : ∀ n, (L.filter fun x => n ≤ j x) =
        (F n) ∪ (L.filter fun x => n+1 ≤ j x) := by
      intro n; ext x
      simp only [F, mem_union, mem_filter]
      constructor
      · rintro ⟨hx,hle⟩
        by_cases he : j x=n
        · exact Or.inl ⟨hx,he⟩
        · exact Or.inr ⟨hx,by omega⟩
      · rintro (⟨hx,he⟩|⟨hx,he⟩) <;> exact ⟨hx,by omega⟩
    have step (n : ℕ) : (∏ x ∈ L.filter (fun x => n ≤ j x),B x) =
        (∏ x ∈ F n,B x)*(∏ x ∈ L.filter (fun x => n+1 ≤ j x),B x) := by
      rw [bucket n, prod_union]
      exact disjoint_left.mpr fun x ha hb => by
        have := (mem_filter.mp (show x∈ L.filter (fun x=> j x=n) from ha)).2
        have := (mem_filter.mp hb).2
        omega
    have h0 := step 0
    simp only [Nat.zero_le,filter_true, Nat.zero_add] at h0
    rw [h0,step 1,step 2,step 3,step 4,step 5,step 6]
    change _ = _ * ∏ x ∈ L.filter (fun x=>7≤j x),B x
    ring
  have fixed (n s : ℕ) (h1 : 3 ≤ 2^s*257^n) (h2 : 2^s*257^n≤10000000000000000) :=
    JointClosedCut.fixed_fibre (L:=F n) h1 h2 (fun x hx => by
      obtain ⟨hxL,he⟩ := mem_filter.mp (show x∈ L.filter (fun x=>j x=n) from hx)
      exact ⟨k x,he ▸ (h x hxL).2⟩) (fun x hx => large x (mem_filter.mp hx).1)
  have bound0 := fixed 0 53 (by decide) (by decide)
  have bound1 := fixed 1 45 (by decide) (by decide)
  have bound2 := fixed 2 37 (by decide) (by decide)
  have bound3 := fixed 3 29 (by decide) (by decide)
  have bound4 := fixed 4 21 (by decide) (by decide)
  have bound5 := fixed 5 13 (by decide) (by decide)
  have bound6 := fixed 6 5 (by decide) (by decide)
  have d := zleaf_bound (z:=257) (by decide) 7 (by decide) R (fun x hx =>
    ⟨k x,j x,(h x (mem_filter.mp hx).1).1,(mem_filter.mp hx).2,(h x (mem_filter.mp hx).1).2⟩)
  have nonneg {K : Finset ℕ} (hK : K ⊆ L) : 0 ≤ ∏ x ∈ K,B x :=
    prod_nonneg fun x hx => B_nonneg (by have := large x (hK hx); omega)
  have prod1 := mul_le_mul bound0 bound1 (nonneg (filter_subset _ _)) (by norm_num)
  have prod2 := mul_le_mul prod1 bound2 (nonneg (filter_subset _ _)) (by norm_num)
  have prod3 := mul_le_mul prod2 bound3 (nonneg (filter_subset _ _)) (by norm_num)
  have prod4 := mul_le_mul prod3 bound4 (nonneg (filter_subset _ _)) (by norm_num)
  have prod5 := mul_le_mul prod4 bound5 (nonneg (filter_subset _ _)) (by norm_num)
  have prod6 := mul_le_mul prod5 bound6 (nonneg (filter_subset _ _)) (by norm_num)
  have hD := mul_le_mul prod6 d (nonneg (filter_subset _ _)) (by norm_num)
  rw [split]
  exact hD.trans (by norm_num)

#print axioms smooth_10000000000000000
end JointClosedCut
