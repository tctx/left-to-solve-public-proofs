import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Push

namespace CommonChargeLeafBudget
open Finset

/-- A shared mandatory leaf in the cheap range can pay for only one label. -/
theorem budget {I : Finset ℕ} {A B p : ℕ} (nonempty : I.Nonempty) (ab : A≤B)
    (j : ℕ→ℕ) (forest : ℕ→Finset ℕ)
    (low : ∀d∈I,A≤j d)
    (leaf : ∀d∈I,j d<B → p∈forest d)
    (apart : ∀d∈I,∀k∈I,d≠k → Disjoint (forest d) (forest k)) :
    A+B*(I.card-1)≤∑d∈I,j d := by
  classical
  have sum_lower {J : Finset ℕ} (h : ∀d∈J,B≤j d) : B*J.card≤∑d∈J,j d := by
    simpa [Nat.mul_comm] using (Finset.sum_le_sum h)
  by_cases cheap : ∃d∈I,j d<B
  · obtain ⟨d,hd,hj⟩ := cheap
    have bound : ∀k∈I.erase d,B≤j k := by
      intro k hk
      obtain ⟨ne,hk⟩ := mem_erase.mp hk
      by_contra! less
      exact Finset.disjoint_left.mp (apart k hk d hd ne) (leaf k hk less) (leaf d hd hj)
    have h := sum_lower bound
    rw [card_erase_of_mem hd] at h
    have eq := Finset.add_sum_erase I j hd
    have lo := low d hd
    omega
  · push_neg at cheap
    obtain ⟨d,hd⟩ := nonempty
    have h := sum_lower (J:=I.erase d) (fun k hk => cheap k (mem_of_mem_erase hk))
    rw [card_erase_of_mem hd] at h
    have eq := Finset.add_sum_erase I j hd
    have lo := low d hd
    omega

#print axioms budget
end CommonChargeLeafBudget
