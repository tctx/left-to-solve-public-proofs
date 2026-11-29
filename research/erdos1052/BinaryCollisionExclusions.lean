import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Logic.Relation
import Mathlib.NumberTheory.LucasPrimality
namespace OriginalSupply
open Finset
theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h


end OriginalSupply
namespace BinaryCollisionExclusions
namespace FastLucasMod
def residue (n g : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j+1,k =>
    let r := residue n g j (k/2)
    (r*r*(if k%2=0 then 1 else g))%n
theorem correct (n g : ℕ) : ∀ j k, k < 2^j →
    (residue n g j k : ZMod n) = (g : ZMod n)^k := by
  intro j
  induction j with
  | zero =>
    intro k hk
    have : k=0 := by simpa using hk
    subst k
    simp [residue]
  | succ j ih =>
    intro k hk
    rw [pow_succ] at hk
    have div : k/2 < 2^j := by omega
    simp only [residue, ZMod.natCast_mod, Nat.cast_mul, ih (k/2) div]
    split
    · rename_i h
      rw [Nat.cast_one,mul_one,← pow_add]
      congr 1
      omega
    · rename_i h
      rw [← pow_add, ← pow_succ]
      congr 1
      omega
theorem eq_one {n g k j : ℕ} (bound : k < 2^j) (h : residue n g j k = 1) :
    (g : ZMod n)^k=1 := by rw [← correct n g j k bound,h,Nat.cast_one]
theorem ne_one {n g k j : ℕ} (bound : k < 2^j) (h : residue n g j k % n ≠ 1 % n) :
    (g : ZMod n)^k≠1 := by
  intro eq
  apply h
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  simpa only [correct n g j k bound,Nat.cast_one] using eq
end FastLucasMod

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_97 : Nat.Prime 97 := by norm_num
private theorem prime_193 : Nat.Prime 193 := by norm_num
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_673 : Nat.Prime 673 := by norm_num
private theorem prime_65537 : Nat.Prime 65537 := by norm_num
private theorem prime_115903 : Nat.Prime 115903 := by norm_num
private theorem prime_22253377 : Nat.Prime 22253377 := by
  apply lucas_primality 22253377 (5 : ZMod 22253377) (FastLucasMod.eq_one (n := 22253377) (g := 5) (j := 25) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 22253377-1 = 2^6*(3^1*(115903^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 22253377) (g := 5) (j := 25) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 22253377) (g := 5) (j := 25) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_115903).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n := 22253377) (g := 5) (j := 25) (by decide) (by decide +kernel)
private theorem prime_78919881726271091143763623681 : Nat.Prime 78919881726271091143763623681 := by
  apply lucas_primality 78919881726271091143763623681 (47 : ZMod 78919881726271091143763623681) (FastLucasMod.eq_one (n := 78919881726271091143763623681) (g := 47) (j := 96) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 78919881726271091143763623681-1 = 2^8*(3^2*(5^1*(7^1*(13^1*(17^1*(97^1*(193^1*(241^1*(673^1*(65537^1*(22253377^1))))))))))) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 78919881726271091143763623681) (g := 47) (j := 96) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 78919881726271091143763623681) (g := 47) (j := 96) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_5).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 78919881726271091143763623681) (g := 47) (j := 96) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_7).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 78919881726271091143763623681) (g := 47) (j := 96) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_13).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 78919881726271091143763623681) (g := 47) (j := 96) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_17).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 78919881726271091143763623681) (g := 47) (j := 96) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_97).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 78919881726271091143763623681) (g := 47) (j := 96) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_193).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 78919881726271091143763623681) (g := 47) (j := 96) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_241).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 78919881726271091143763623681) (g := 47) (j := 96) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_673).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 78919881726271091143763623681) (g := 47) (j := 96) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_65537).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 78919881726271091143763623681) (g := 47) (j := 96) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_22253377).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n := 78919881726271091143763623681) (g := 47) (j := 96) (by decide) (by decide +kernel)
private theorem prime_39459940863135545571881811841 : Nat.Prime 39459940863135545571881811841 := by
  apply lucas_primality 39459940863135545571881811841 (23 : ZMod 39459940863135545571881811841) (FastLucasMod.eq_one (n := 39459940863135545571881811841) (g := 23) (j := 95) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 39459940863135545571881811841-1 = 2^7*(3^2*(5^1*(7^1*(13^1*(17^1*(97^1*(193^1*(241^1*(673^1*(65537^1*(22253377^1))))))))))) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 39459940863135545571881811841) (g := 23) (j := 95) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 39459940863135545571881811841) (g := 23) (j := 95) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_5).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 39459940863135545571881811841) (g := 23) (j := 95) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_7).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 39459940863135545571881811841) (g := 23) (j := 95) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_13).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 39459940863135545571881811841) (g := 23) (j := 95) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_17).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 39459940863135545571881811841) (g := 23) (j := 95) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_97).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 39459940863135545571881811841) (g := 23) (j := 95) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_193).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 39459940863135545571881811841) (g := 23) (j := 95) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_241).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 39459940863135545571881811841) (g := 23) (j := 95) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_673).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 39459940863135545571881811841) (g := 23) (j := 95) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_65537).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 39459940863135545571881811841) (g := 23) (j := 95) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_22253377).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n := 39459940863135545571881811841) (g := 23) (j := 95) (by decide) (by decide +kernel)
private theorem prime_19729970431567772785940905921 : Nat.Prime 19729970431567772785940905921 := by
  apply lucas_primality 19729970431567772785940905921 (22 : ZMod 19729970431567772785940905921) (FastLucasMod.eq_one (n := 19729970431567772785940905921) (g := 22) (j := 94) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 19729970431567772785940905921-1 = 2^6*(3^2*(5^1*(7^1*(13^1*(17^1*(97^1*(193^1*(241^1*(673^1*(65537^1*(22253377^1))))))))))) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 19729970431567772785940905921) (g := 22) (j := 94) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 19729970431567772785940905921) (g := 22) (j := 94) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_5).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 19729970431567772785940905921) (g := 22) (j := 94) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_7).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 19729970431567772785940905921) (g := 22) (j := 94) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_13).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 19729970431567772785940905921) (g := 22) (j := 94) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_17).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 19729970431567772785940905921) (g := 22) (j := 94) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_97).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 19729970431567772785940905921) (g := 22) (j := 94) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_193).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 19729970431567772785940905921) (g := 22) (j := 94) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_241).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 19729970431567772785940905921) (g := 22) (j := 94) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_673).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 19729970431567772785940905921) (g := 22) (j := 94) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_65537).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 19729970431567772785940905921) (g := 22) (j := 94) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_22253377).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n := 19729970431567772785940905921) (g := 22) (j := 94) (by decide) (by decide +kernel)
private theorem prime_9864985215783886392970452961 : Nat.Prime 9864985215783886392970452961 := by
  apply lucas_primality 9864985215783886392970452961 (22 : ZMod 9864985215783886392970452961) (FastLucasMod.eq_one (n := 9864985215783886392970452961) (g := 22) (j := 93) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 9864985215783886392970452961-1 = 2^5*(3^2*(5^1*(7^1*(13^1*(17^1*(97^1*(193^1*(241^1*(673^1*(65537^1*(22253377^1))))))))))) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 9864985215783886392970452961) (g := 22) (j := 93) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 9864985215783886392970452961) (g := 22) (j := 93) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_5).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 9864985215783886392970452961) (g := 22) (j := 93) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_7).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 9864985215783886392970452961) (g := 22) (j := 93) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_13).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 9864985215783886392970452961) (g := 22) (j := 93) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_17).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 9864985215783886392970452961) (g := 22) (j := 93) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_97).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 9864985215783886392970452961) (g := 22) (j := 93) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_193).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 9864985215783886392970452961) (g := 22) (j := 93) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_241).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 9864985215783886392970452961) (g := 22) (j := 93) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_673).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 9864985215783886392970452961) (g := 22) (j := 93) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_65537).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 9864985215783886392970452961) (g := 22) (j := 93) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_22253377).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n := 9864985215783886392970452961) (g := 22) (j := 93) (by decide) (by decide +kernel)

/-- An ordinary prime in a seed at an odd divisor of m occurs in the full
binary seed. This only uses divisibility of the geometric sum. -/
private theorem root_lift {r k m : ℕ} (hm : Odd m) (d : k∣m)
    (h : r∣256^k+1) : r∣2^(8*m)+1 := by
  obtain ⟨t,rfl⟩ := d
  have ot := (Nat.odd_mul.mp hm).2
  have up : 256^k+1 ∣ (256^k)^t+1 := by simpa using ot.nat_add_dvd_pow_add_pow (256^k) 1
  have a : (2:ℕ)^8=256 := by decide
  simpa only [pow_mul,a] using h.trans up

theorem no_5 {P : Finset ℕ} {m e : ℕ} (hm : Odd m)
    (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p)) :
    ¬5∣m := by
  intro d
  have hz : Nat.Prime 257 := by norm_num
  have core (r : ℕ) (rp : r.Prime) (rd : r∣257^e) : r∈({257}:Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp hz).mp (rp.dvd_of_dvd_pow rd))
  obtain ⟨step,root,owner,_,_,_,_,_⟩ := OriginalSupply.facts
    (fun p h => And.intro (hp p h).1 (hp p h).2.1) core bal
  have h4278255361 : 4278255361∈P := root 4278255361 (by norm_num) (by decide) (by decide) (root_lift hm d (by decide +kernel))
  have h2139127681 : 2139127681∈P := step 2139127681 (by norm_num) (by decide) (by decide) 4278255361 h4278255361 (by decide)
  have h101 : 101∈P := step 101 (by norm_num) (by decide) (by decide) 2139127681 h2139127681 (by decide)
  have h10589741 : 10589741∈P := step 10589741 (by norm_num) (by decide) (by decide) 2139127681 h2139127681 (by decide)
  exact (by decide : 101≠10589741) (owner 3 (by norm_num) (by decide) (by decide) 101 h101 10589741 h10589741 (by decide) (by decide))
#print axioms no_5
theorem no_7 {P : Finset ℕ} {m e : ℕ} (hm : Odd m)
    (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p)) :
    ¬7∣m := by
  intro d
  have hz : Nat.Prime 257 := by norm_num
  have core (r : ℕ) (rp : r.Prime) (rd : r∣257^e) : r∈({257}:Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp hz).mp (rp.dvd_of_dvd_pow rd))
  obtain ⟨step,root,owner,_,_,_,_,_⟩ := OriginalSupply.facts
    (fun p h => And.intro (hp p h).1 (hp p h).2.1) core bal
  have h5153 : 5153∈P := root 5153 (by norm_num) (by decide) (by decide) (root_lift hm d (by decide +kernel))
  have h54410972897 : 54410972897∈P := root 54410972897 (by norm_num) (by decide) (by decide) (root_lift hm d (by decide +kernel))
  exact (by decide : 5153≠54410972897) (owner 3 (by norm_num) (by decide) (by decide) 5153 h5153 54410972897 h54410972897 (by decide) (by decide))
#print axioms no_7
theorem no_13 {P : Finset ℕ} {m e : ℕ} (hm : Odd m)
    (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p)) :
    ¬13∣m := by
  intro d
  have hz : Nat.Prime 257 := by norm_num
  have core (r : ℕ) (rp : r.Prime) (rd : r∣257^e) : r∈({257}:Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp hz).mp (rp.dvd_of_dvd_pow rd))
  obtain ⟨step,root,owner,_,_,_,_,_⟩ := OriginalSupply.facts
    (fun p h => And.intro (hp p h).1 (hp p h).2.1) core bal
  have h78919881726271091143763623681 : 78919881726271091143763623681∈P := root 78919881726271091143763623681 prime_78919881726271091143763623681 (by decide) (by decide) (root_lift hm d (by decide +kernel))
  have h39459940863135545571881811841 : 39459940863135545571881811841∈P := step 39459940863135545571881811841 prime_39459940863135545571881811841 (by decide) (by decide) 78919881726271091143763623681 h78919881726271091143763623681 (by decide)
  have h19729970431567772785940905921 : 19729970431567772785940905921∈P := step 19729970431567772785940905921 prime_19729970431567772785940905921 (by decide) (by decide) 39459940863135545571881811841 h39459940863135545571881811841 (by decide)
  have h9864985215783886392970452961 : 9864985215783886392970452961∈P := step 9864985215783886392970452961 prime_9864985215783886392970452961 (by decide) (by decide) 19729970431567772785940905921 h19729970431567772785940905921 (by decide)
  have h18457 : 18457∈P := step 18457 (by norm_num) (by decide) (by decide) 9864985215783886392970452961 h9864985215783886392970452961 (by decide)
  exact (by decide : 9864985215783886392970452961≠18457) (owner 11 (by norm_num) (by decide) (by decide) 9864985215783886392970452961 h9864985215783886392970452961 18457 h18457 (by decide) (by decide))
#print axioms no_13
end BinaryCollisionExclusions
