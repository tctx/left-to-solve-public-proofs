import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.Ring.GeomSum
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

private theorem one_of_odd_not_three {p : ℕ} (odd : p%2=1) (no : p%4≠3) :
    p≡1 [MOD 4] := by
  have a := (Nat.mod_mod_of_dvd p (by decide : 2∣4)).trans odd
  have b := Nat.mod_lt p (by decide : 0<4)
  change p%4=1
  omega

private theorem root_four {p m : ℕ} (pos : 0<m) (pp : p.Prime) (div : p∣256^m+1) :
    p≡1 [MOD 4] := by
  letI : Fact p.Prime := ⟨pp⟩
  have even : 2∣256^m := (by decide : 2∣256).trans (dvd_pow_self _ pos.ne')
  have p2 : p≠2 := fun eq => (by decide : ¬2∣1)
    ((Nat.dvd_add_right even).mp (eq ▸ div))
  apply one_of_odd_not_three (Nat.odd_iff.mp (pp.odd_of_ne_two p2))
  apply ZMod.exists_sq_eq_neg_one_iff.mp
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at hz
  have sq : ((16:ZMod p)^m)^2=(256:ZMod p)^m := by
    rw [←pow_mul,Nat.mul_comm m 2,pow_mul]
    norm_num
  refine ⟨(16:ZMod p)^m,?_⟩
  calc
    (-1:ZMod p) = 256^m := by linear_combination -hz
    _ = _ := by rw [←sq,pow_two]

/-- An actual shifted-power quotient has a binary root whose shift has
an ordinary odd prime divisor congruent to something other than 1 mod 256. -/
theorem mixed_quotient {m : ℕ} (odd : Odd m) (large : 1<m) :
    ∃ p r : ℕ, p.Prime ∧ p∣(256^m+1)/257 ∧ p∣256^m+1 ∧ ¬p≡1 [MOD 512] ∧
      r.Prime ∧ r≠2 ∧ r≠257 ∧ r∣p+1 ∧ ¬r≡1 [MOD 256] := by
  have div : 257∣256^m+1 := by simpa using odd.nat_add_dvd_pow_add_pow 256 1
  let w := (256^m+1)/257
  have whole : 257*w=256^m+1 := Nat.mul_div_cancel' div
  have mpos : 0<m := by omega
  have wpos : 0<w := by
    by_contra! zero
    have : w=0 := by omega
    simp [this] at whole
  have wd : w∣256^m+1 := whole ▸ dvd_mul_left _ _
  have power : 512∣256^m := (by decide : 512∣256^2).trans (pow_dvd_pow 256 large)
  have modseed : 257*w≡1 [MOD 512] := by
    rw [whole]
    exact (Nat.modEq_zero_iff_dvd.mpr power).add_right 1
  have res : w≡257 [MOD 512] := by
    have inv := (show 257*257≡1 [MOD 512] by decide).mul_right w
    rw [Nat.mul_assoc,one_mul] at inv
    exact inv.symm.trans (by simpa using modseed.mul_left 257)
  obtain ⟨p,r,pp,pw,pb,rp,r2,rz,rd,rb⟩ := root_from_fiber wpos res
    (fun p pp pd => root_four mpos pp (pd.trans wd))
  exact ⟨p,r,pp,pw,pw.trans wd,pb,rp,r2,rz,rd,rb⟩
#print axioms mixed_quotient
end BinaryMixedDescent
