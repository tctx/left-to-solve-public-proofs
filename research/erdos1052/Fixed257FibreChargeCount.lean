import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Fixed257FibreChargeCount
open Finset

/-- A prime-index fibre cannot spend precisely one charge if its mass is below 257/256. -/
theorem compensate {γ M : ℚ} {b : ℤ} {C : ℕ} (positive : 0<C)
    (glo : 256/257 < γ) (ghi : γ<1) (lo : 1<M) (hi : M<257/256)
    (eq : M=(2:ℚ)^b*(257/256)^C/γ) : 2≤C := by
  by_contra! h
  have one : C=1 := by omega
  rw [one,pow_one] at eq
  have gp : 0<γ := by linarith
  have cross := (eq_div_iff (ne_of_gt gp)).mp eq
  by_cases bh : 0≤b
  · have hpow : (1:ℚ)≤2^b := one_le_zpow₀ (by norm_num) bh
    have hmul := mul_lt_mul_of_pos_left ghi (by linarith : 0<M)
    linarith
  · have hpow := zpow_le_zpow_right₀ (a:=(2:ℚ)) (by norm_num) (show b≤-1 by omega)
    norm_num at hpow
    have hmul := mul_lt_mul_of_pos_right lo gp
    linarith

/-- One uncharged fibre leaves strictly less than 257/256 Euler mass for any other fibre. -/
theorem small_other {U M : ℚ} (high : 2/(257/256:ℚ)<U) (pair : U*M≤2) :
    M<257/256 := by
  by_contra! h
  have up : 0<U := by linarith
  have := mul_le_mul_of_nonneg_left h up.le
  linarith

/-- A unique empty charge is paid for by any one fibre with at least two
charges. All other fibres contribute at least one. -/
theorem count {F : Finset ℕ} {C : ℕ → ℕ}
    (unique : ∀ z∈F, ∀ y∈F, C z=0 → C y=0 → z=y)
    (extra : ∀ z∈F, C z=0 → ∃ q∈F, 2≤C q) : F.card≤∑ d∈F,C d := by
  have positive_count (S : Finset ℕ) (h : ∀ d∈S, 1≤C d) : S.card≤∑d∈S,C d := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum h
  by_cases zero : ∃ z∈F, C z=0
  · obtain ⟨z,hz,cz⟩ := zero
    obtain ⟨q,hq,cq⟩ := extra z hz cz
    have qz : q≠z := by rintro rfl; omega
    have qe : q∈F.erase z := mem_erase.mpr ⟨qz,hq⟩
    have rem := positive_count ((F.erase z).erase q) (by
      intro d hd
      obtain ⟨dz,hF⟩ := mem_erase.mp (mem_erase.mp hd).2
      by_contra! h
      exact dz (unique d hF z hz (by omega) cz))
    have cards₁ := Finset.card_erase_add_one hz
    have cards₂ := Finset.card_erase_add_one qe
    have sums₁ := Finset.sum_erase_add _ C hz
    have sums₂ := Finset.sum_erase_add _ C qe
    omega
  · exact positive_count F (fun d hd => Nat.one_le_iff_ne_zero.mpr (fun hc => zero ⟨d,hd,hc⟩))

/-- The seed consumes one copy of 257. Nontrivial divisors index the remaining
fibres; pairwise Euler bounds force unique zero and prime-index compensation. -/
theorem divisor_count {m e : ℕ} (hm : m≠0) (C : ℕ → ℕ) (M γ : ℕ → ℚ)
    (budget : 1+∑ d∈m.divisors.erase 1, C d ≤ e)
    (empty_mass : ∀ d∈m.divisors.erase 1, C d=0 → 2/(257/256:ℚ) < M d)
    (pair : ∀ d∈m.divisors.erase 1, ∀ r∈m.divisors.erase 1, d≠r → M d*M r≤2)
    (prime : ∀ r∈m.divisors.erase 1, r.Prime → 0<C r ∧ 256/257<γ r ∧ γ r<1 ∧
      1<M r ∧ ∃ b : ℤ, M r=(2:ℚ)^b*(257/256)^(C r)/γ r) : m.divisors.card≤e := by
  let F := m.divisors.erase 1
  have small (z) (hz : z∈F) (cz : C z=0) (r) (hr : r∈F) (ne : z≠r) :
      M r<257/256 := small_other (empty_mass z hz cz) (pair z hz r hr ne)
  have index := count (F:=F) (C:=C) (by
    intro z hz y hy cz cy
    by_contra ne
    have a := small z hz cz y hy ne
    have b := empty_mass y hy cy
    linarith) (by
    intro z hz cz
    have m1 : m≠1 := by rintro rfl; simp [F] at hz
    obtain ⟨r,rp,rm⟩ := Nat.exists_prime_and_dvd m1
    have hr : r∈F := mem_erase.mpr ⟨rp.ne_one,Nat.mem_divisors.mpr ⟨rm,hm⟩⟩
    obtain ⟨cp,glo,ghi,lo,b,eq⟩ := prime r hr rp
    have ne : z≠r := by rintro rfl; omega
    exact ⟨r,hr,compensate cp glo ghi lo (small z hz cz r hr ne) eq⟩)
  have card : F.card+1=m.divisors.card := Finset.card_erase_add_one (Nat.one_mem_divisors.mpr hm)
  change 1+∑d∈F,C d ≤ e at budget
  omega

/-- Actual finite disjoint charge labels supply the seed-plus-fibres budget. -/
theorem disjoint_budget (F pool : Finset ℕ) (seed : ℕ) (hs : seed∈pool)
    (credits : ℕ → Finset ℕ) (disj : (F : Set ℕ).PairwiseDisjoint credits)
    (available : ∀ d∈F, credits d ⊆ pool.erase seed) :
    1+∑d∈F,(credits d).card ≤ pool.card := by
  have sub : F.biUnion credits ⊆ pool.erase seed := by
    intro i hi
    obtain ⟨d,hd,hdi⟩ := mem_biUnion.mp hi
    exact available d hd hdi
  have total := Finset.card_le_card sub
  rw [Finset.card_biUnion disj] at total
  have slots := Finset.card_erase_add_one hs
  omega

/-- An uncharged positive-even-support fibre has γ>1. The integer binary
exponent must then be positive, forcing Euler mass above 2/(257/256). -/
theorem high_zero {γ M : ℚ} {b : ℤ} (glo : 1<γ) (ghi : γ<257/256)
    (lo : 1<M) (eq : M=(2:ℚ)^b/γ) : 2/(257/256:ℚ)<M := by
  have gp : 0<γ := by linarith
  have cross := (eq_div_iff gp.ne').mp eq
  have gain := mul_lt_mul_of_pos_right lo gp
  have bi : 1≤b := by
    by_contra! h
    have p := zpow_le_zpow_right₀ (a:=(2:ℚ)) (by norm_num) (show b≤0 by omega)
    rw [zpow_zero] at p
    linarith
  have p := zpow_le_zpow_right₀ (a:=(2:ℚ)) (by norm_num) bi
  rw [zpow_one] at p
  have upper := mul_lt_mul_of_pos_left ghi (by linarith : 0<M)
  linarith

#print axioms disjoint_budget
#print axioms high_zero
#print axioms compensate
#print axioms count
#print axioms divisor_count
end Fixed257FibreChargeCount
