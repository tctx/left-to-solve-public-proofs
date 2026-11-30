import PrimeRayShiftWord
import PrimeRayLocalWindow
namespace PrimeRayReturn
open private PrimeRayReturn.prefixes from PrimeRayShiftWord

/-- For each recurrence multiple C, a missing repeat occurs among prefixes
of length at most (C+1)^p, even over the shift alphabet reduced modulo ord_p(2). -/
theorem prime_bounded_segment (p b : ℕ → ℕ) (C M : ℕ) (horizon : (C+1)^(p 0)≤M)
    (pr : ∀i≤M,(p i).Prime) (higher : ∀i,0 < i → i≤M → p 0 < p i)
    (odd : 2 < p 0) (step : ∀i<M,p (i+1)+1=2^(b i)*p i) :
    let h := orderOf (2 : ZMod (p 0))
    ∃ n : ℕ, 0<n ∧ n≤(C+1)^(p 0 - 1) ∧
      ∀ t, 0<t → t≤C*n → ¬ ∀ i<n, b (t+i)%h=b i%h := by
  classical
  letI : Fact (p 0).Prime := ⟨pr 0 (Nat.zero_le _)⟩
  have two : (2 : ZMod (p 0)) ≠ 0 := by
    intro hz
    have dv := (ZMod.natCast_eq_zero_iff 2 (p 0)).mp (by simpa using hz)
    exact (Nat.not_le_of_gt odd) (Nat.le_of_dvd (by decide) dv)
  let w (i : ℕ) : Equiv.Perm (ZMod (p 0)) :=
    (Equiv.mulLeft₀ ((2 : ZMod (p 0))^(b i)) (pow_ne_zero _ two)).trans (Equiv.subRight 1)
  have act : ∀ i≤M, PrimeRayReturn.prefixes w i 0 = (p i : ZMod (p 0)) := by
    intro i
    induction i with
    | zero => simp [PrimeRayReturn.prefixes]
    | succ i ih =>
      intro hi
      change (2 : ZMod (p 0))^(b i) * PrimeRayReturn.prefixes w i 0 - 1 = _
      rw [ih (Nat.le_of_succ_le hi)]
      apply sub_eq_iff_eq_add.mpr
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
        congrArg (fun n : ℕ => (n : ZMod (p 0))) (step i hi).symm
  letI : NeZero (p 0) := ⟨(pr 0 (Nat.zero_le _)).ne_zero⟩
  obtain ⟨n,pos,bound,miss⟩ := inside_window (PrimeRayReturn.prefixes w) w (0 : ZMod (p 0)) C rfl (fun _=>rfl)
    (fun j hj bound hit => by
      have hjM : j≤M := (by simpa only [ZMod.card] using bound : j≤(C+1)^(p 0)).trans horizon
      have zero : (p j : ZMod (p 0))=0 := (act j hjM).symm.trans hit
      exact (higher j hj hjM).ne ((Nat.prime_dvd_prime_iff_eq (pr 0 (Nat.zero_le _)) (pr j hjM)).mp
        ((ZMod.natCast_eq_zero_iff _ _).mp zero)))
  refine ⟨n,pos,by simpa only [ZMod.card] using bound,?_⟩
  intro t ht tb periodic
  apply miss t ht tb
  intro i hi
  have same := congrArg (fun n : ℕ => (2 : ZMod (p 0))^n) (periodic i hi)
  simp only [pow_mod_orderOf] at same
  apply Equiv.ext
  intro x
  change (2 : ZMod (p 0))^(b (t+i))*x-1 = 2^(b i)*x-1
  rw [same]

#print axioms prime_bounded_segment
end PrimeRayReturn
