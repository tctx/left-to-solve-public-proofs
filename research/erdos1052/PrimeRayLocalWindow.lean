import PrimeRayFiniteGrowth
import Mathlib.Data.Fintype.Card

namespace PrimeRayReturn

/-- On q colours, if the initial colour is never revisited, some prefix of
length at most (C+1)^(q-1) has no other occurrence starting in its next C lengths.
Only the indicated finite horizon is needed for the no-return assumption. -/
theorem inside_window {α : Type*} [Fintype α] [DecidableEq α]
    (H w : ℕ → Equiv.Perm α) (z : α) (C : ℕ) (start : H 0=1)
    (step : ∀i,H (i+1)=w i * H i)
    (avoids : ∀j,0<j → j≤(C+1)^(Fintype.card α) → H j z≠z) :
    ∃ n : ℕ, 0<n ∧ n≤(C+1)^(Fintype.card α - 1) ∧
      ∀t,0<t → t≤C*n → ¬∀i<n,w (t+i)=w i := by
  classical
  let q := Fintype.card α
  by_contra! no_unique
  have growth : ∀k≤q, ∃n, 0<n ∧ n≤(C+1)^k ∧ k+1≤(seenRoots H z n).card := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨1,by decide,by simp,Finset.card_pos.mpr ⟨z,?_⟩⟩
      exact mem_seenRoots.mpr ⟨0,by decide,by simp [start]⟩
    | succ k ih =>
      intro hk
      have kq := Nat.le_of_succ_le hk
      obtain ⟨n,hn,nb,count⟩ := ih kq
      have pow_le (j l : ℕ) (h : j≤l) : (C+1)^j≤(C+1)^l :=
        Nat.pow_le_pow_right (Nat.succ_pos C) h
      obtain ⟨t,ht,tb,rep⟩ := no_unique n hn (nb.trans (pow_le _ _ (by omega : k≤q-1)))
      have bound : t+n≤(C+1)^(k+1) := calc
        t+n ≤ C*n+n := Nat.add_le_add_right tb n
        _ = (C+1)*n := (Nat.succ_mul C n).symm
        _ ≤ (C+1)*(C+1)^k := Nat.mul_le_mul_left _ nb
        _ = _ := by rw [Nat.pow_succ, Nat.mul_comm]
      have shift : ∀i≤n,H (t+i)=H i * H t := by
        intro i
        induction i with
        | zero =>
          intro _
          simp [start]
        | succ i ih =>
          intro h
          rw [← Nat.add_assoc,step,step i,rep i h,ih (Nat.le_of_succ_le h),mul_assoc]
      have more := repeat_grows H z (by simp [start]) ht shift
        (fun j hj hjb => avoids j hj (hjb.trans (bound.trans (pow_le _ _ hk))))
      exact ⟨t+n,Nat.add_pos_left ht n,bound,Nat.succ_le_of_lt (lt_of_le_of_lt count more)⟩
  obtain ⟨n,_,_,count⟩ := growth q (Nat.le_refl q)
  exact Nat.not_succ_le_self q (count.trans (Finset.card_le_univ _))

#print axioms inside_window
end PrimeRayReturn
