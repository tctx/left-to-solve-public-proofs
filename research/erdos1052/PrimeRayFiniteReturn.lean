import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Group.Basic

namespace PrimeRayReturn

/-- A prefix of a finite-state trajectory already contains its entire range. -/
theorem prefix_spans {G : Type*} [Finite G] (H : ℕ → G) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, ∃ j ≤ N, H j = H i := by
  classical
  let S := Set.range H
  letI := Fintype.ofFinite S
  let first (x : S) : ℕ := Classical.choose x.property
  let bound := Finset.univ.sup first
  refine ⟨bound + 1, Nat.zero_lt_succ _, ?_⟩
  intro i
  let x : S := ⟨H i, i, rfl⟩
  exact ⟨first x, (Finset.le_sup (f:=first) (Finset.mem_univ x)).trans (Nat.le_succ bound),
    Classical.choose_spec x.property⟩

/-- If a trajectory in a finite group never returns to the identity, the word of
left multipliers has a prefix that cannot reappear at any positive offset. -/
theorem unique_prefix {G : Type*} [Group G] [Finite G] (w H : ℕ → G)
    (start : H 0 = 1) (step : ∀ i, H (i+1) = w i * H i)
    (avoids : ∀ i, 0 < i → H i ≠ 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ t, 0 < t → ¬ ∀ i < N, w (t+i) = w i := by
  classical
  obtain ⟨N,pos,spans⟩ := prefix_spans H
  refine ⟨N,pos,?_⟩
  intro t positive repeatWord
  have shift : ∀ i ≤ N, H (t+i) = H i * H t := by
    intro i
    induction i with
    | zero => simp [start]
    | succ i ih =>
      intro h
      rw [← Nat.add_assoc,step,step i,repeatWord i h,ih (Nat.le_of_succ_le h),mul_assoc]
  let S := Set.range H
  have inside (x : S) : x.val * H t ∈ S := by
    obtain ⟨i,hi⟩ := x.property
    obtain ⟨j,hj,eq⟩ := spans i
    exact ⟨t+j,(shift j hj).trans (congrArg (· * H t) (eq.trans hi))⟩
  let move (x : S) : S := ⟨x.val * H t, inside x⟩
  have injective : Function.Injective move := by
    intro x y eq
    exact Subtype.ext (mul_right_cancel (congrArg Subtype.val eq))
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective injective (⟨1,0,start⟩ : S)
  have one : x.val * H t = 1 := congrArg Subtype.val hx
  obtain ⟨i,hi⟩ := x.property
  obtain ⟨j,hj,eq⟩ := spans i
  exact avoids (t+j) (Nat.add_pos_left positive j)
    ((shift j hj).trans ((congrArg (· * H t) (eq.trans hi)).trans one))

#print axioms unique_prefix
end PrimeRayReturn
