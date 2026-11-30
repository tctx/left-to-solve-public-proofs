import Mathlib.NumberTheory.LucasPrimality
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

namespace K19MissingChild
private theorem p2 : Nat.Prime 2 := Nat.prime_two
private theorem p3 : Nat.Prime 3 := by
  apply lucas_primality 3 (2 : ZMod 3) (FastLucasMod.eq_one (n:=3) (g:=2) (j:=2) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 3-1 = 2^1 by decide] at hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p2).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=3) (g:=2) (j:=2) (by decide) (by decide +kernel)
private theorem p5 : Nat.Prime 5 := by
  apply lucas_primality 5 (2 : ZMod 5) (FastLucasMod.eq_one (n:=5) (g:=2) (j:=3) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 5-1 = 2^2 by decide] at hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p2).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=5) (g:=2) (j:=3) (by decide) (by decide +kernel)
private theorem p7 : Nat.Prime 7 := by
  apply lucas_primality 7 (3 : ZMod 7) (FastLucasMod.eq_one (n:=7) (g:=3) (j:=3) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 7-1 = 2^1*(3^1) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=7) (g:=3) (j:=3) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p3).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=7) (g:=3) (j:=3) (by decide) (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by
  apply lucas_primality 43 (3 : ZMod 43) (FastLucasMod.eq_one (n:=43) (g:=3) (j:=6) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 43-1 = 2^1*(3^1*(7^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=43) (g:=3) (j:=6) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=43) (g:=3) (j:=6) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p7).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=43) (g:=3) (j:=6) (by decide) (by decide +kernel)
private theorem p271 : Nat.Prime 271 := by
  apply lucas_primality 271 (6 : ZMod 271) (FastLucasMod.eq_one (n:=271) (g:=6) (j:=9) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 271-1 = 2^1*(3^3*(5^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=271) (g:=6) (j:=9) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=271) (g:=6) (j:=9) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p5).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=271) (g:=6) (j:=9) (by decide) (by decide +kernel)
private theorem p449 : Nat.Prime 449 := by
  apply lucas_primality 449 (3 : ZMod 449) (FastLucasMod.eq_one (n:=449) (g:=3) (j:=9) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 449-1 = 2^6*(7^1) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=449) (g:=3) (j:=9) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p7).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=449) (g:=3) (j:=9) (by decide) (by decide +kernel)
private theorem p6287 : Nat.Prime 6287 := by
  apply lucas_primality 6287 (7 : ZMod 6287) (FastLucasMod.eq_one (n:=6287) (g:=7) (j:=13) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 6287-1 = 2^1*(7^1*(449^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=6287) (g:=7) (j:=13) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p7).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=6287) (g:=7) (j:=13) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p449).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=6287) (g:=7) (j:=13) (by decide) (by decide +kernel)
private theorem p10256737541 : Nat.Prime 10256737541 := by
  apply lucas_primality 10256737541 (2 : ZMod 10256737541) (FastLucasMod.eq_one (n:=10256737541) (g:=2) (j:=34) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 10256737541-1 = 2^2*(5^1*(7^1*(43^1*(271^1*(6287^1))))) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=10256737541) (g:=2) (j:=34) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p5).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=10256737541) (g:=2) (j:=34) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p7).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=10256737541) (g:=2) (j:=34) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p43).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=10256737541) (g:=2) (j:=34) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p271).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=10256737541) (g:=2) (j:=34) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p6287).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=10256737541) (g:=2) (j:=34) (by decide) (by decide +kernel)
theorem p4538298659766271 : Nat.Prime 4538298659766271 := by
  apply lucas_primality 4538298659766271 (6 : ZMod 4538298659766271) (FastLucasMod.eq_one (n:=4538298659766271) (g:=6) (j:=53) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 4538298659766271-1 = 2^1*(3^1*(5^1*(7^3*(43^1*(10256737541^1))))) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=4538298659766271) (g:=6) (j:=53) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=4538298659766271) (g:=6) (j:=53) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p5).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=4538298659766271) (g:=6) (j:=53) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p7).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=4538298659766271) (g:=6) (j:=53) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p43).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=4538298659766271) (g:=6) (j:=53) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p10256737541).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=4538298659766271) (g:=6) (j:=53) (by decide) (by decide +kernel)
#print axioms p4538298659766271
end K19MissingChild
