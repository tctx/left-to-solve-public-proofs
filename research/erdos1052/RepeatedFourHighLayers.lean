import RepeatedPrimeCollision

namespace RepeatedFourHighLayers
open Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_79164837199873 : Nat.Prime 79164837199873 := by
  apply lucas_primality 79164837199873 (5:ZMod 79164837199873) (FastLucasMod.eq_one (n:=79164837199873) (g:=5) (j:=47) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 79164837199873-1=2^43*(3^2) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=79164837199873) (g:=5) (j:=47) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=79164837199873) (g:=5) (j:=47) (by decide) (by decide +kernel)
private theorem prime_39582418599937 : Nat.Prime 39582418599937 := by
  apply lucas_primality 39582418599937 (5:ZMod 39582418599937) (FastLucasMod.eq_one (n:=39582418599937) (g:=5) (j:=46) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 39582418599937-1=2^42*(3^2) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=39582418599937) (g:=5) (j:=46) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=39582418599937) (g:=5) (j:=46) (by decide) (by decide +kernel)
private theorem prime_163 : Nat.Prime 163 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_919 : Nat.Prime 919 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_1048573 : Nat.Prime 1048573 := by
  apply lucas_primality 1048573 (2:ZMod 1048573) (FastLucasMod.eq_one (n:=1048573) (g:=2) (j:=20) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 1048573-1=2^2*(3^3*(7^1*(19^1*(73^1)))) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=1048573) (g:=2) (j:=20) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=1048573) (g:=2) (j:=20) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_7).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=1048573) (g:=2) (j:=20) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_19).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=1048573) (g:=2) (j:=20) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_73).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=1048573) (g:=2) (j:=20) (by decide) (by decide +kernel)
private theorem prime_121418461963 : Nat.Prime 121418461963 := by
  apply lucas_primality 121418461963 (5:ZMod 121418461963) (FastLucasMod.eq_one (n:=121418461963) (g:=5) (j:=37) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 121418461963-1=2^1*(3^2*(7^1*(919^1*(1048573^1)))) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=121418461963) (g:=5) (j:=37) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=121418461963) (g:=5) (j:=37) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_7).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=121418461963) (g:=5) (j:=37) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_919).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=121418461963) (g:=5) (j:=37) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_1048573).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=121418461963) (g:=5) (j:=37) (by decide) (by decide +kernel)
private theorem prime_29 : Nat.Prime 29 := by norm_num
theorem excluded_42 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=2^42*u) (odd : Odd u) : False := by
  apply RepeatedPrimeCollision.exclude hn rep exp odd prime_79164837199873 (by decide) (by decide)
    (HighLayerWitnesses.witness (by decide +kernel))
  intro P m79164837199873 closed unique
  have m39582418599937 := closed 39582418599937 prime_39582418599937 (by decide) (by decide) 79164837199873 m79164837199873 (by decide)
  have m163 := closed 163 prime_163 (by decide) (by decide) 39582418599937 m39582418599937 (by decide)
  have m41 := closed 41 prime_41 (by decide) (by decide) 163 m163 (by decide)
  have m121418461963 := closed 121418461963 prime_121418461963 (by decide) (by decide) 39582418599937 m39582418599937 (by decide)
  have m29 := closed 29 prime_29 (by decide) (by decide) 121418461963 m121418461963 (by decide)
  have eq := unique 3 prime_3 (by decide) (by decide) 41 m41 29 m29 (by decide) (by decide)
  exact (by decide : 41≠29) eq
#print axioms excluded_42
private theorem prime_541 : Nat.Prime 541 := by norm_num
private theorem prime_342625415401046017 : Nat.Prime 342625415401046017 := by
  apply lucas_primality 342625415401046017 (5:ZMod 342625415401046017) (FastLucasMod.eq_one (n:=342625415401046017) (g:=5) (j:=59) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 342625415401046017-1=2^46*(3^2*(541^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=342625415401046017) (g:=5) (j:=59) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=342625415401046017) (g:=5) (j:=59) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_541).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=342625415401046017) (g:=5) (j:=59) (by decide) (by decide +kernel)
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_11777 : Nat.Prime 11777 := by
  apply lucas_primality 11777 (3:ZMod 11777) (FastLucasMod.eq_one (n:=11777) (g:=3) (j:=14) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 11777-1=2^9*(23^1) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=11777) (g:=3) (j:=14) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_23).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=11777) (g:=3) (j:=14) (by decide) (by decide +kernel)
private theorem prime_235541 : Nat.Prime 235541 := by
  apply lucas_primality 235541 (2:ZMod 235541) (FastLucasMod.eq_one (n:=235541) (g:=2) (j:=18) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 235541-1=2^2*(5^1*(11777^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=235541) (g:=2) (j:=18) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_5).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=235541) (g:=2) (j:=18) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_11777).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=235541) (g:=2) (j:=18) (by decide) (by decide +kernel)
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_4337 : Nat.Prime 4337 := by
  apply lucas_primality 4337 (3:ZMod 4337) (FastLucasMod.eq_one (n:=4337) (g:=3) (j:=13) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 4337-1=2^4*(271^1) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=4337) (g:=3) (j:=13) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_271).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=4337) (g:=3) (j:=13) (by decide) (by decide +kernel)
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_10739 : Nat.Prime 10739 := by
  apply lucas_primality 10739 (6:ZMod 10739) (FastLucasMod.eq_one (n:=10739) (g:=6) (j:=14) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 10739-1=2^1*(7^1*(13^1*(59^1))) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=10739) (g:=6) (j:=14) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_7).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=10739) (g:=6) (j:=14) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_13).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=10739) (g:=6) (j:=14) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_59).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=10739) (g:=6) (j:=14) (by decide) (by decide +kernel)
private theorem prime_11923211009 : Nat.Prime 11923211009 := by
  apply lucas_primality 11923211009 (3:ZMod 11923211009) (FastLucasMod.eq_one (n:=11923211009) (g:=3) (j:=34) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 11923211009-1=2^8*(4337^1*(10739^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=11923211009) (g:=3) (j:=34) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_4337).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=11923211009) (g:=3) (j:=34) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_10739).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=11923211009) (g:=3) (j:=34) (by decide) (by decide +kernel)
theorem excluded_45 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=2^45*u) (odd : Odd u) : False := by
  apply RepeatedPrimeCollision.exclude hn rep exp odd prime_342625415401046017 (by decide) (by decide)
    (HighLayerWitnesses.witness (by decide +kernel))
  intro P m342625415401046017 closed unique
  have m235541 := closed 235541 prime_235541 (by decide) (by decide) 342625415401046017 m342625415401046017 (by decide)
  have m11923211009 := closed 11923211009 prime_11923211009 (by decide) (by decide) 342625415401046017 m342625415401046017 (by decide)
  have eq := unique 3 prime_3 (by decide) (by decide) 235541 m235541 11923211009 m11923211009 (by decide) (by decide)
  exact (by decide : 235541≠11923211009) eq
#print axioms excluded_45
private theorem prime_133697524242821069689105416193 : Nat.Prime 133697524242821069689105416193 := by
  apply lucas_primality 133697524242821069689105416193 (5:ZMod 133697524242821069689105416193) (FastLucasMod.eq_one (n:=133697524242821069689105416193) (g:=5) (j:=97) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 133697524242821069689105416193-1=2^92*(3^3) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=133697524242821069689105416193) (g:=5) (j:=97) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=133697524242821069689105416193) (g:=5) (j:=97) (by decide) (by decide +kernel)
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_433 : Nat.Prime 433 := by norm_num
private theorem prime_14723 : Nat.Prime 14723 := by
  apply lucas_primality 14723 (2:ZMod 14723) (FastLucasMod.eq_one (n:=14723) (g:=2) (j:=14) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 14723-1=2^1*(17^1*(433^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=14723) (g:=2) (j:=14) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_17).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=14723) (g:=2) (j:=14) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_433).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=14723) (g:=2) (j:=14) (by decide) (by decide +kernel)
private theorem prime_4151887 : Nat.Prime 4151887 := by
  apply lucas_primality 4151887 (3:ZMod 4151887) (FastLucasMod.eq_one (n:=4151887) (g:=3) (j:=22) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 4151887-1=2^1*(3^1*(47^1*(14723^1))) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=4151887) (g:=3) (j:=22) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=4151887) (g:=3) (j:=22) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_47).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=4151887) (g:=3) (j:=22) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_14723).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=4151887) (g:=3) (j:=22) (by decide) (by decide +kernel)
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_8803 : Nat.Prime 8803 := by
  apply lucas_primality 8803 (2:ZMod 8803) (FastLucasMod.eq_one (n:=8803) (g:=2) (j:=14) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 8803-1=2^1*(3^3*(163^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=8803) (g:=2) (j:=14) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=8803) (g:=2) (j:=14) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_163).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=8803) (g:=2) (j:=14) (by decide) (by decide +kernel)
private theorem prime_5334619 : Nat.Prime 5334619 := by
  apply lucas_primality 5334619 (2:ZMod 5334619) (FastLucasMod.eq_one (n:=5334619) (g:=2) (j:=23) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 5334619-1=2^1*(3^1*(101^1*(8803^1))) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=5334619) (g:=2) (j:=23) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=5334619) (g:=2) (j:=23) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_101).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=5334619) (g:=2) (j:=23) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_8803).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=5334619) (g:=2) (j:=23) (by decide) (by decide +kernel)
private theorem prime_21338477 : Nat.Prime 21338477 := by
  apply lucas_primality 21338477 (2:ZMod 21338477) (FastLucasMod.eq_one (n:=21338477) (g:=2) (j:=25) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 21338477-1=2^2*(5334619^1) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=21338477) (g:=2) (j:=25) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_5334619).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=21338477) (g:=2) (j:=25) (by decide) (by decide +kernel)
private theorem prime_128030863 : Nat.Prime 128030863 := by
  apply lucas_primality 128030863 (5:ZMod 128030863) (FastLucasMod.eq_one (n:=128030863) (g:=5) (j:=27) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 128030863-1=2^1*(3^1*(21338477^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=128030863) (g:=5) (j:=27) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=128030863) (g:=5) (j:=27) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_21338477).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=128030863) (g:=5) (j:=27) (by decide) (by decide +kernel)
theorem excluded_91 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=2^91*u) (odd : Odd u) : False := by
  apply RepeatedPrimeCollision.exclude hn rep exp odd prime_133697524242821069689105416193 (by decide) (by decide)
    (HighLayerWitnesses.witness (by decide +kernel))
  intro P m133697524242821069689105416193 closed unique
  have m4151887 := closed 4151887 prime_4151887 (by decide) (by decide) 133697524242821069689105416193 m133697524242821069689105416193 (by decide)
  have m128030863 := closed 128030863 prime_128030863 (by decide) (by decide) 133697524242821069689105416193 m133697524242821069689105416193 (by decide)
  have eq := unique 13 prime_13 (by decide) (by decide) 4151887 m4151887 128030863 m128030863 (by decide) (by decide)
  exact (by decide : 4151887≠128030863) eq
#print axioms excluded_91
private theorem prime_127 : Nat.Prime 127 := by norm_num
private theorem prime_3956530206203538652940238202865713153 : Nat.Prime 3956530206203538652940238202865713153 := by
  apply lucas_primality 3956530206203538652940238202865713153 (5:ZMod 3956530206203538652940238202865713153) (FastLucasMod.eq_one (n:=3956530206203538652940238202865713153) (g:=5) (j:=122) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 3956530206203538652940238202865713153-1=2^113*(3^1*(127^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=3956530206203538652940238202865713153) (g:=5) (j:=122) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=3956530206203538652940238202865713153) (g:=5) (j:=122) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_127).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=3956530206203538652940238202865713153) (g:=5) (j:=122) (by decide) (by decide +kernel)
theorem excluded_110 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=2^110*u) (odd : Odd u) : False := by
  apply RepeatedPrimeCollision.exclude hn rep exp odd prime_3956530206203538652940238202865713153 (by decide) (by decide)
    (HighLayerWitnesses.witness (by decide +kernel))
  intro P m3956530206203538652940238202865713153 closed unique
  have m13 := closed 13 prime_13 (by decide) (by decide) 3956530206203538652940238202865713153 m3956530206203538652940238202865713153 (by decide)
  have eq := unique 7 prime_7 (by decide) (by decide) 3956530206203538652940238202865713153 m3956530206203538652940238202865713153 13 m13 (by decide) (by decide)
  exact (by decide : 3956530206203538652940238202865713153≠13) eq
#print axioms excluded_110
end RepeatedFourHighLayers
