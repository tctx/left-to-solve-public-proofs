import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.End

namespace PrimeRayReturn
open Finset

/-- Starting colours that hit the designated colour within the first n letters. -/
def seenRoots {α : Type*} [DecidableEq α] (H : ℕ → Equiv.Perm α) (z : α) (n : ℕ) :
    Finset α := (range (n+1)).image (fun i => (H i).symm z)

theorem mem_seenRoots {α : Type*} [DecidableEq α] {H : ℕ → Equiv.Perm α}
    {z x : α} {n : ℕ} : x ∈ seenRoots H z n ↔ ∃i≤n, H i x = z := by
  simp only [seenRoots,mem_image,mem_range,Nat.lt_succ_iff]
  exact exists_congr fun i => and_congr_right fun _ => (H i).symm_apply_eq.trans eq_comm

/-- Every repeated prefix of a finite return-free ray adds at least one
previously unseen starting colour, regardless of the multiplier group size. -/
theorem repeat_grows {α : Type*} [DecidableEq α] (H : ℕ → Equiv.Perm α) (z : α)
    (start : H 0 z=z) {n t : ℕ} (pos : 0<t)
    (shift : ∀i≤n,H (t+i)=H i * H t)
    (avoids : ∀j,0<j → j≤t+n → H j z≠z) :
    (seenRoots H z n).card < (seenRoots H z (t+n)).card := by
  classical
  let V := seenRoots H z n
  let W := seenRoots H z (t+n)
  have sub : V⊆W := by
    intro x hx
    obtain ⟨i,hi,eq⟩ := mem_seenRoots.mp hx
    exact mem_seenRoots.mpr ⟨i,hi.trans (Nat.le_add_left n t),eq⟩
  have translated : V.image (H t).symm ⊆ W := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,eq⟩ := mem_seenRoots.mp hy
    apply mem_seenRoots.mpr
    refine ⟨t+i,Nat.add_le_add_left hi t,?_⟩
    rw [shift i hi,Equiv.Perm.mul_apply,Equiv.apply_symm_apply,eq]
  by_contra! bad
  have same : V=W := eq_of_subset_of_card_le sub bad
  have onto : V.image (H t).symm=W := eq_of_subset_of_card_le translated (by
    rw [card_image_of_injective V (H t).symm.injective,same])
  have hz : z∈V := mem_seenRoots.mpr ⟨0,Nat.zero_le _,start⟩
  have hit : z∈V.image (H t).symm := onto.symm ▸ (same ▸ hz : z∈W)
  obtain ⟨y,hy,eq⟩ := mem_image.mp hit
  obtain ⟨i,hi,root⟩ := mem_seenRoots.mp hy
  have step : H t z=y := by rw [← eq,Equiv.apply_symm_apply]
  exact avoids (t+i) (Nat.add_pos_left pos i) (Nat.add_le_add_left hi t)
    (by rw [shift i hi,Equiv.Perm.mul_apply,step,root])

#print axioms repeat_grows
end PrimeRayReturn
