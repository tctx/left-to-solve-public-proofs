import BinaryEvenRadicalFork
import SingleLeaf255Rigidity
import Mathlib.Algebra.Polynomial.Taylor

/-! A simple-root lift and the exact exponent modulus at 257. -/
namespace BinaryMixedIndexClasses
open Polynomial BinaryFibreFactorization

/-- A polynomial whose derivative is a unit modulo p on a residue class
preserves all higher powers of p in differences within that class. -/
theorem lift_difference {p x y : ℤ} (k : ℕ) (f : ℤ[X]) (prime : Prime p)
    (xy : p∣x-y) (unit : ¬p∣f.derivative.eval y)
    (images : p^k∣f.eval x-f.eval y) : p^k∣x-y := by
  obtain ⟨c,eq⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add y (x-y)
  rw [show y+(x-y)=x by ring] at eq
  let z := c*(x-y)+f.derivative.eval y
  have factor : f.eval x-f.eval y=(x-y)*z := by dsimp only [z];linear_combination -eq
  have nz : ¬p∣z := by
    intro h
    exact unit ((dvd_add_right (dvd_mul_of_dvd_right xy c)).mp h)
  have cop := (prime.irreducible.isCoprime_or_dvd z).resolve_right nz
  exact (cop.pow_left (m:=k)).dvd_of_dvd_mul_right (factor ▸ images)

private theorem exp_cancel {t l s : ℕ} (tp : 0<t) (unit : ¬257∣t)
    (lo : s≤l) (so : Odd s) (lp : Odd l)
    (same : 256^(t*l)≡256^(t*s) [MOD 257^8]) : 257^7∣l-s := by
  by_cases eq : s=l
  · simp [eq]
  let z := (l-s)/2
  have diff : l=s+2*z := by obtain ⟨a,ha⟩:=lp;obtain ⟨b,hb⟩:=so;dsimp only [z];omega
  have zp : 0<z := by clear * - eq diff lo;omega
  letI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  have power_eq : 256^(t*l)=256^(t*s)*65536^(t*z) := by
    rw [show t*l=t*s+2*(t*z) by rw [diff];ring,pow_add,pow_mul 256 2 (t*z),show (256:ℕ)^2=65536 by decide]
  have cop := ((by decide : Nat.Coprime 257 256).pow_left 8).pow_right (t*s)
  have baseEqv : 65536^(t*z)≡1 [MOD 257^8] := Nat.ModEq.cancel_left_of_coprime cop
    (by rw [←power_eq,mul_one];exact same)
  have dvd := baseEqv.symm.dvd'
  have positive : 1<65536^(t*z) := Nat.one_lt_pow (Nat.mul_pos tp zp).ne' (by decide)
  have floor := (padicValNat_dvd_iff_le (by clear * - positive;omega : 65536^(t*z)-1≠0)).mp dvd
  have lte := padicValNat.pow_sub_pow (p:=257) (x:=65536) (y:=1)
    (by decide) (by decide) (by decide) (by decide) (Nat.mul_pos tp zp).ne'
  have first : padicValNat 257 (65536-1)=1 := by
    rw [show 65536-1=257^1*255 by decide,padicValNat.mul (by decide) (by decide),
      padicValNat.prime_pow,padicValNat.eq_zero_of_not_dvd (by decide : ¬257∣255)]
  rw [one_pow,first,padicValNat.mul tp.ne' zp.ne',padicValNat.eq_zero_of_not_dvd unit] at lte
  have out := (padicValNat_dvd_iff_le zp.ne').mpr (show 7≤padicValNat 257 z by clear * - lte floor;omega)
  rw [show l-s=2*z by clear * - diff;omega]
  exact dvd_mul_of_dvd_right out 2

theorem powers_injective {t l s : ℕ} (tp : 0<t) (unit : ¬257∣t) (so : Odd s) (lp : Odd l)
    (same : 256^(t*l)≡256^(t*s) [MOD 257^8]) : l≡s [MOD 257^7] := by
  rcases le_total s l with h|h
  · exact ((Nat.modEq_iff_dvd' h).mpr (exp_cancel tp unit h so lp same)).symm
  · exact (Nat.modEq_iff_dvd' h).mpr (exp_cancel tp unit h lp so same.symm)

#print axioms lift_difference
#print axioms powers_injective

end BinaryMixedIndexClasses
