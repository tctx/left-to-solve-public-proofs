import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace BinaryMixedDescent

theorem prime_not_one {M w : ℕ} (pos : 0<w) (bad : ¬w≡1 [MOD M]) :
    ∃ p : ℕ,p.Prime ∧ p∣w ∧ ¬p≡1 [MOD M] := by
  induction w using induction_on_primes with
  | zero => omega
  | one => exact (bad .rfl).elim
  | prime_mul p a pp ih =>
    by_cases pr : p≡1 [MOD M]
    · have ap : 0<a := Nat.pos_of_ne_zero (fun h => by simp [h] at pos)
      have ab : ¬a≡1 [MOD M] := fun h => bad (by simpa using pr.mul h)
      obtain ⟨r,rp,rd,rb⟩ := ih ap ab
      exact ⟨r,rp,dvd_mul_of_dvd_right rd _,rb⟩
    · exact ⟨p,pp,dvd_mul_right _ _,pr⟩

/-- An odd half-shift with a detectable residue defect has an odd ordinary child.
This works at all dyadic levels through 256, so it can be iterated. -/
theorem smaller_residue {p L : ℕ} (four : p≡1 [MOD 4])
    (z : 257≡1 [MOD L]) (bad : ¬p≡1 [MOD 2*L]) :
    ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r≠257 ∧ r∣p+1 ∧ ¬r≡1 [MOD L] := by
  have odd : p%2=1 := (Nat.mod_mod_of_dvd p (by decide : 2∣4)).symm.trans
    (by change p%4%2=1; rw [show p%4=1 from four])
  let w := (p+1)/2
  have pair : 2*w=p+1 := by dsimp [w]; omega
  have pos : 0<w := by omega
  have badw : ¬w≡1 [MOD L] := by
    intro hw
    apply bad
    apply Nat.ModEq.add_right_cancel' 1
    have scaled := hw.mul_left' 2
    simpa only [pair,Nat.mul_one] using scaled
  obtain ⟨r,rp,dv,rb⟩ := prime_not_one pos badw
  have r2 : r≠2 := by
    rintro rfl
    obtain ⟨u,hu⟩ := dv
    have h4 : p%4=1 := four
    omega
  exact ⟨r,rp,r2,fun h => rb (h ▸ z),pair ▸ dvd_mul_of_dvd_right dv 2,rb⟩

theorem root_from_fiber {w : ℕ} (pos : 0<w) (res : w≡257 [MOD 512])
    (root : ∀ p : ℕ,p.Prime → p∣w → p≡1 [MOD 4]) :
    ∃ p r : ℕ, p.Prime ∧ p∣w ∧ ¬p≡1 [MOD 512] ∧
      r.Prime ∧ r≠2 ∧ r≠257 ∧ r∣p+1 ∧ ¬r≡1 [MOD 256] := by
  have bad : ¬w≡1 [MOD 512] := fun h => (by decide : ¬257≡1 [MOD 512]) (res.symm.trans h)
  obtain ⟨p,pp,pw,pb⟩ := prime_not_one pos bad
  have ord := root p pp pw
  obtain ⟨r,rp,r2,rz,rd,rb⟩ := smaller_residue ord (by decide : 257≡1 [MOD 256]) pb
  exact ⟨p,r,pp,pw,pb,rp,r2,rz,rd,rb⟩

#print axioms root_from_fiber
end BinaryMixedDescent
