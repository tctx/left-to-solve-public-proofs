import RepeatedIndexCollision

namespace RepeatedNineteenOddIndices
open Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_191 : Nat.Prime 191 := by norm_num
private theorem prime_37 : Nat.Prime 37 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_179 : Nat.Prime 179 := by norm_num
private theorem prime_7877 : Nat.Prime 7877 := by
  apply lucas_primality 7877 (2:ZMod 7877) (FastLucasMod.eq_one (n:=7877) (g:=2) (j:=13) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 7877-1=2^2*(11^1*(179^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=7877) (g:=2) (j:=13) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_11).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=7877) (g:=2) (j:=13) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_179).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=7877) (g:=2) (j:=13) (by decide) (by decide +kernel)
private theorem prime_582899 : Nat.Prime 582899 := by
  apply lucas_primality 582899 (2:ZMod 582899) (FastLucasMod.eq_one (n:=582899) (g:=2) (j:=20) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 582899-1=2^1*(37^1*(7877^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=582899) (g:=2) (j:=20) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_37).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=582899) (g:=2) (j:=20) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_7877).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=582899) (g:=2) (j:=20) (by decide) (by decide +kernel)
private theorem prime_1165799 : Nat.Prime 1165799 := by
  apply lucas_primality 1165799 (13:ZMod 1165799) (FastLucasMod.eq_one (n:=1165799) (g:=13) (j:=21) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 1165799-1=2^1*(582899^1) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=1165799) (g:=13) (j:=21) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_582899).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=1165799) (g:=13) (j:=21) (by decide) (by decide +kernel)
private theorem prime_1634387375423489 : Nat.Prime 1634387375423489 := by
  apply lucas_primality 1634387375423489 (3:ZMod 1634387375423489) (FastLucasMod.eq_one (n:=1634387375423489) (g:=3) (j:=51) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 1634387375423489-1=2^20*(7^1*(191^1*(1165799^1))) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=1634387375423489) (g:=3) (j:=51) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_7).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=1634387375423489) (g:=3) (j:=51) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_191).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=1634387375423489) (g:=3) (j:=51) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_1165799).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=1634387375423489) (g:=3) (j:=51) (by decide) (by decide +kernel)
private theorem prime_3 : Nat.Prime 3 := by norm_num
theorem excluded_19_7 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=(2^19*7)*u) (odd : Odd u) : False := by
  apply RepeatedIndexCollision.at_exponent hn rep exp odd prime_1634387375423489 (by decide) (by decide)
    (by rw [Nat.mul_comm (2^19) 7,pow_mul]; exact HighLayerWitnesses.witness (by decide +kernel))
  intro P m1634387375423489 m5 closed unique
  have eq := unique 3 prime_3 (by decide) (by decide) 5 m5 1634387375423489 m1634387375423489 (by decide) (by decide)
  exact (by decide : 5≠1634387375423489) eq
#print axioms excluded_19_7
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_13631489 : Nat.Prime 13631489 := by
  apply lucas_primality 13631489 (15:ZMod 13631489) (FastLucasMod.eq_one (n:=13631489) (g:=15) (j:=24) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 13631489-1=2^20*(13^1) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=13631489) (g:=15) (j:=24) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_13).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=13631489) (g:=15) (j:=24) (by decide) (by decide +kernel)
theorem excluded_19_13 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=(2^19*13)*u) (odd : Odd u) : False := by
  apply RepeatedIndexCollision.at_exponent hn rep exp odd prime_13631489 (by decide) (by decide)
    (by rw [Nat.mul_comm (2^19) 13,pow_mul]; exact HighLayerWitnesses.witness (by decide +kernel))
  intro P m13631489 m5 closed unique
  have eq := unique 3 prime_3 (by decide) (by decide) 5 m5 13631489 m13631489 (by decide) (by decide)
  exact (by decide : 5≠13631489) eq
#print axioms excluded_19_13
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_43571478529 : Nat.Prime 43571478529 := by
  apply lucas_primality 43571478529 (11:ZMod 43571478529) (FastLucasMod.eq_one (n:=43571478529) (g:=11) (j:=36) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 43571478529-1=2^20*(3^7*(19^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=43571478529) (g:=11) (j:=36) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=43571478529) (g:=11) (j:=36) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_19).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=43571478529) (g:=11) (j:=36) (by decide) (by decide +kernel)
private theorem prime_23 : Nat.Prime 23 := by norm_num
theorem excluded_19_19 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=(2^19*19)*u) (odd : Odd u) : False := by
  apply RepeatedIndexCollision.at_exponent hn rep exp odd prime_43571478529 (by decide) (by decide)
    (by rw [Nat.mul_comm (2^19) 19,pow_mul]; exact HighLayerWitnesses.witness (by decide +kernel))
  intro P m43571478529 m5 closed unique
  have m23 := closed 23 prime_23 (by decide) (by decide) 43571478529 m43571478529 (by decide)
  have eq := unique 3 prime_3 (by decide) (by decide) 5 m5 23 m23 (by decide) (by decide)
  exact (by decide : 5≠23) eq
#print axioms excluded_19_19
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_577 : Nat.Prime 577 := by norm_num
private theorem prime_56736533708801 : Nat.Prime 56736533708801 := by
  apply lucas_primality 56736533708801 (3:ZMod 56736533708801) (FastLucasMod.eq_one (n:=56736533708801) (g:=3) (j:=46) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 56736533708801-1=2^20*(5^2*(11^2*(31^1*(577^1)))) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=56736533708801) (g:=3) (j:=46) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_5).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=56736533708801) (g:=3) (j:=46) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_11).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=56736533708801) (g:=3) (j:=46) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_31).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=56736533708801) (g:=3) (j:=46) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_577).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=56736533708801) (g:=3) (j:=46) (by decide) (by decide +kernel)
theorem excluded_19_31 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=(2^19*31)*u) (odd : Odd u) : False := by
  apply RepeatedIndexCollision.at_exponent hn rep exp odd prime_56736533708801 (by decide) (by decide)
    (by rw [Nat.mul_comm (2^19) 31,pow_mul]; exact HighLayerWitnesses.witness (by decide +kernel))
  intro P m56736533708801 m5 closed unique
  have eq := unique 3 prime_3 (by decide) (by decide) 5 m5 56736533708801 m56736533708801 (by decide) (by decide)
  exact (by decide : 5≠56736533708801) eq
#print axioms excluded_19_31
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num
private theorem prime_1298100117307393 : Nat.Prime 1298100117307393 := by
  apply lucas_primality 1298100117307393 (15:ZMod 1298100117307393) (FastLucasMod.eq_one (n:=1298100117307393) (g:=15) (j:=51) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 1298100117307393-1=2^21*(3^3*(7^1*(23^2*(41^1*(151^1))))) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=1298100117307393) (g:=15) (j:=51) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=1298100117307393) (g:=15) (j:=51) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_7).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=1298100117307393) (g:=15) (j:=51) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_23).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=1298100117307393) (g:=15) (j:=51) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_41).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=1298100117307393) (g:=15) (j:=51) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_151).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=1298100117307393) (g:=15) (j:=51) (by decide) (by decide +kernel)
private theorem prime_971 : Nat.Prime 971 := by norm_num
theorem excluded_19_41 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=(2^19*41)*u) (odd : Odd u) : False := by
  apply RepeatedIndexCollision.at_exponent hn rep exp odd prime_1298100117307393 (by decide) (by decide)
    (by rw [Nat.mul_comm (2^19) 41,pow_mul]; exact HighLayerWitnesses.witness (by decide +kernel))
  intro P m1298100117307393 m5 closed unique
  have m971 := closed 971 prime_971 (by decide) (by decide) 1298100117307393 m1298100117307393 (by decide)
  have eq := unique 3 prime_3 (by decide) (by decide) 5 m5 971 m971 (by decide) (by decide)
  exact (by decide : 5≠971) eq
#print axioms excluded_19_41
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_147849217 : Nat.Prime 147849217 := by
  apply lucas_primality 147849217 (5:ZMod 147849217) (FastLucasMod.eq_one (n:=147849217) (g:=5) (j:=28) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 147849217-1=2^20*(3^1*(47^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=147849217) (g:=5) (j:=28) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=147849217) (g:=5) (j:=28) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_47).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=147849217) (g:=5) (j:=28) (by decide) (by decide +kernel)
theorem excluded_19_47 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=(2^19*47)*u) (odd : Odd u) : False := by
  apply RepeatedIndexCollision.at_exponent hn rep exp odd prime_147849217 (by decide) (by decide)
    (by rw [Nat.mul_comm (2^19) 47,pow_mul]; exact HighLayerWitnesses.witness (by decide +kernel))
  intro P m147849217 m5 closed unique
  have m11 := closed 11 prime_11 (by decide) (by decide) 147849217 m147849217 (by decide)
  have eq := unique 3 prime_3 (by decide) (by decide) 5 m5 11 m11 (by decide) (by decide)
  exact (by decide : 5≠11) eq
#print axioms excluded_19_47
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_185597953 : Nat.Prime 185597953 := by
  apply lucas_primality 185597953 (5:ZMod 185597953) (FastLucasMod.eq_one (n:=185597953) (g:=5) (j:=28) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 185597953-1=2^20*(3^1*(59^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=185597953) (g:=5) (j:=28) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=185597953) (g:=5) (j:=28) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_59).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=185597953) (g:=5) (j:=28) (by decide) (by decide +kernel)
private theorem prime_1289 : Nat.Prime 1289 := by
  apply lucas_primality 1289 (6:ZMod 1289) (FastLucasMod.eq_one (n:=1289) (g:=6) (j:=11) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 1289-1=2^3*(7^1*(23^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=1289) (g:=6) (j:=11) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_7).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=1289) (g:=6) (j:=11) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_23).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=1289) (g:=6) (j:=11) (by decide) (by decide +kernel)
theorem excluded_19_59 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=(2^19*59)*u) (odd : Odd u) : False := by
  apply RepeatedIndexCollision.at_exponent hn rep exp odd prime_185597953 (by decide) (by decide)
    (by rw [Nat.mul_comm (2^19) 59,pow_mul]; exact HighLayerWitnesses.witness (by decide +kernel))
  intro P m185597953 m5 closed unique
  have m1289 := closed 1289 prime_1289 (by decide) (by decide) 185597953 m185597953 (by decide)
  have eq := unique 3 prime_3 (by decide) (by decide) 5 m5 1289 m1289 (by decide) (by decide)
  exact (by decide : 5≠1289) eq
#print axioms excluded_19_59
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem prime_70254593 : Nat.Prime 70254593 := by
  apply lucas_primality 70254593 (3:ZMod 70254593) (FastLucasMod.eq_one (n:=70254593) (g:=3) (j:=27) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 70254593-1=2^20*(67^1) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=70254593) (g:=3) (j:=27) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_67).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=70254593) (g:=3) (j:=27) (by decide) (by decide +kernel)
theorem excluded_19_67 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=(2^19*67)*u) (odd : Odd u) : False := by
  apply RepeatedIndexCollision.at_exponent hn rep exp odd prime_70254593 (by decide) (by decide)
    (by rw [Nat.mul_comm (2^19) 67,pow_mul]; exact HighLayerWitnesses.witness (by decide +kernel))
  intro P m70254593 m5 closed unique
  have eq := unique 3 prime_3 (by decide) (by decide) 5 m5 70254593 m70254593 (by decide) (by decide)
  exact (by decide : 5≠70254593) eq
#print axioms excluded_19_67
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_167 : Nat.Prime 167 := by norm_num
private theorem prime_2710036283393 : Nat.Prime 2710036283393 := by
  apply lucas_primality 2710036283393 (3:ZMod 2710036283393) (FastLucasMod.eq_one (n:=2710036283393) (g:=3) (j:=42) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 2710036283393-1=2^22*(53^1*(73^1*(167^1))) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=2710036283393) (g:=3) (j:=42) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_53).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=2710036283393) (g:=3) (j:=42) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_73).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=2710036283393) (g:=3) (j:=42) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_167).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=2710036283393) (g:=3) (j:=42) (by decide) (by decide +kernel)
theorem excluded_19_73 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=(2^19*73)*u) (odd : Odd u) : False := by
  apply RepeatedIndexCollision.at_exponent hn rep exp odd prime_2710036283393 (by decide) (by decide)
    (by rw [Nat.mul_comm (2^19) 73,pow_mul]; exact HighLayerWitnesses.witness (by decide +kernel))
  intro P m2710036283393 m5 closed unique
  have eq := unique 3 prime_3 (by decide) (by decide) 5 m5 2710036283393 m2710036283393 (by decide) (by decide)
  exact (by decide : 5≠2710036283393) eq
#print axioms excluded_19_73
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_4351590401 : Nat.Prime 4351590401 := by
  apply lucas_primality 4351590401 (3:ZMod 4351590401) (FastLucasMod.eq_one (n:=4351590401) (g:=3) (j:=33) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 4351590401-1=2^21*(5^2*(83^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=4351590401) (g:=3) (j:=33) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_5).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=4351590401) (g:=3) (j:=33) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_83).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=4351590401) (g:=3) (j:=33) (by decide) (by decide +kernel)
theorem excluded_19_83 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=(2^19*83)*u) (odd : Odd u) : False := by
  apply RepeatedIndexCollision.at_exponent hn rep exp odd prime_4351590401 (by decide) (by decide)
    (by rw [Nat.mul_comm (2^19) 83,pow_mul]; exact HighLayerWitnesses.witness (by decide +kernel))
  intro P m4351590401 m5 closed unique
  have eq := unique 3 prime_3 (by decide) (by decide) 5 m5 4351590401 m4351590401 (by decide) (by decide)
  exact (by decide : 5≠4351590401) eq
#print axioms excluded_19_83
end RepeatedNineteenOddIndices
