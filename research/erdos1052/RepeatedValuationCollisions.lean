import Official257Layer24Collision
import Mathlib.NumberTheory.Fermat

/-! Exact source divisors for 2-adic layers of the sole repeated prime 257.
The Fermat-order lower bound gives primality directly for these small
multiples of the order. Ordinary shifts then violate squarefreeness or
supply the same prime twice. -/
namespace RepeatedValuationCollisions
open Finset
private theorem source_prime {p k : ℕ} (pos : 1<p) (odd : Odd p)
    (src : p∣(257:ℕ)^(2^k)+1) (small : p<(2^(k+1)+1)^2) : p.Prime := by
  by_contra np
  have prime := Nat.minFac_prime pos.ne'
  have divides := Nat.minFac_dvd p
  have ne : p.minFac≠2 := by
    intro eq
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (eq ▸ divides))
  obtain ⟨t,form⟩ := Nat.pow_pow_add_primeFactors_one_lt prime ne (divides.trans src)
  have tp : 0<t := by
    by_contra! zero
    rw [show t=0 by omega,zero_mul] at form
    have := prime.two_le
    omega
  have low := Nat.le_mul_of_pos_left (2^(k+1)) tp
  have lower := Nat.pow_le_pow_left (show 2^(k+1)+1≤p.minFac by omega) 2
  exact small.not_ge (lower.trans (Nat.minFac_sq_le_self (by omega) np))

private theorem impossible {n k u p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=2^k*u) (odd : Odd u)
    (src : p∣(257:ℕ)^(2^k)+1) (pr : p.Prime) (p2 : p≠2) (p257 : p≠257)
    (bad : ∀P : Finset ℕ,p∈P →
      (∀c : ℕ,c.Prime → c≠2 → c≠257 → ∀v∈P,c∣v+1 → c∈P) →
      (∀c : ℕ,c.Prime → c≠2 → c≠257 → ∀v∈P,∀w∈P,c∣v+1 → c∣w+1 → v=w) →
      (∀c : ℕ,c.Prime → c≠2 → c≠257 → ∀v∈P,¬c*c∣v+1) → False) : False := by
  obtain ⟨zp,z2,_⟩ := (rep 257).mpr rfl
  obtain ⟨zd,simple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' rep
  obtain ⟨ordinary,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨zp,zd,hn.2.ne'⟩) z2 simple
  have core (q : ℕ) (qp : q.Prime) (qd : q∣257^(n.factorization 257)) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq qp zp).mp (qp.dvd_of_dvd_pow qd))
  obtain ⟨closed,_,unique,_,_,sq,root,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts ordinary core bal
  have lift : (257:ℕ)^(2^k)+1∣1+257^(n.factorization 257) := by
    rw [exp,pow_mul,Nat.add_comm 1]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow ((257:ℕ)^(2^k)) 1
  exact bad _ (root p pr p2 (by simpa using p257) (src.trans lift))
    (fun c cp c2 cz=>closed c cp c2 (by simpa using cz))
    (fun c cp c2 cz=>unique c cp c2 (by simpa using cz))
    (fun c cp c2 cz=>sq c cp c2 (by simpa using cz))

private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem prime_809 : Nat.Prime 809 := by norm_num
private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_283 : Nat.Prime 283 := by norm_num
private theorem prime_11321 : Nat.Prime 11321 := by
  apply lucas_primality 11321 (3 : ZMod 11321) (FastLucasMod.eq_one (n := 11321) (g := 3) (j := 14) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 11321-1 = 2^3*(5^1*(283^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 11321) (g := 3) (j := 14) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_5).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 11321) (g := 3) (j := 14) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_283).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n := 11321) (g := 3) (j := 14) (by decide) (by decide +kernel)
private theorem prime_11777 : Nat.Prime 11777 := by
  apply lucas_primality 11777 (3 : ZMod 11777) (FastLucasMod.eq_one (n := 11777) (g := 3) (j := 14) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 11777-1 = 2^9*(23^1) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 11777) (g := 3) (j := 14) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_23).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n := 11777) (g := 3) (j := 14) (by decide) (by decide +kernel)
private theorem prime_235541 : Nat.Prime 235541 := by
  apply lucas_primality 235541 (2 : ZMod 235541) (FastLucasMod.eq_one (n := 235541) (g := 2) (j := 18) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 235541-1 = 2^2*(5^1*(11777^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 235541) (g := 2) (j := 18) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_5).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 235541) (g := 2) (j := 18) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_11777).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n := 235541) (g := 2) (j := 18) (by decide) (by decide +kernel)
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_433 : Nat.Prime 433 := by norm_num
private theorem prime_14723 : Nat.Prime 14723 := by
  apply lucas_primality 14723 (2 : ZMod 14723) (FastLucasMod.eq_one (n := 14723) (g := 2) (j := 14) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 14723-1 = 2^1*(17^1*(433^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 14723) (g := 2) (j := 14) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_17).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 14723) (g := 2) (j := 14) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_433).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n := 14723) (g := 2) (j := 14) (by decide) (by decide +kernel)
private theorem prime_4151887 : Nat.Prime 4151887 := by
  apply lucas_primality 4151887 (3 : ZMod 4151887) (FastLucasMod.eq_one (n := 4151887) (g := 3) (j := 22) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 4151887-1 = 2^1*(3^1*(47^1*(14723^1))) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 4151887) (g := 3) (j := 22) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 4151887) (g := 3) (j := 22) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_47).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 4151887) (g := 3) (j := 22) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_14723).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n := 4151887) (g := 3) (j := 22) (by decide) (by decide +kernel)
private theorem prime_197 : Nat.Prime 197 := by norm_num
private theorem prime_5654689 : Nat.Prime 5654689 := by
  apply lucas_primality 5654689 (11 : ZMod 5654689) (FastLucasMod.eq_one (n := 5654689) (g := 11) (j := 23) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 5654689-1 = 2^5*(3^1*(13^1*(23^1*(197^1)))) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 5654689) (g := 11) (j := 23) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 5654689) (g := 11) (j := 23) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_13).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 5654689) (g := 11) (j := 23) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_23).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 5654689) (g := 11) (j := 23) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_197).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n := 5654689) (g := 11) (j := 23) (by decide) (by decide +kernel)
private theorem prime_8803 : Nat.Prime 8803 := by norm_num
private theorem prime_5334619 : Nat.Prime 5334619 := by
  apply lucas_primality 5334619 (2 : ZMod 5334619) (FastLucasMod.eq_one (n := 5334619) (g := 2) (j := 23) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 5334619-1 = 2^1*(3^1*(101^1*(8803^1))) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 5334619) (g := 2) (j := 23) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 5334619) (g := 2) (j := 23) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_101).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 5334619) (g := 2) (j := 23) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_8803).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n := 5334619) (g := 2) (j := 23) (by decide) (by decide +kernel)
private theorem prime_21338477 : Nat.Prime 21338477 := by
  apply lucas_primality 21338477 (2 : ZMod 21338477) (FastLucasMod.eq_one (n := 21338477) (g := 2) (j := 25) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 21338477-1 = 2^2*(5334619^1) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 21338477) (g := 2) (j := 25) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_5334619).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n := 21338477) (g := 2) (j := 25) (by decide) (by decide +kernel)
private theorem prime_128030863 : Nat.Prime 128030863 := by
  apply lucas_primality 128030863 (5 : ZMod 128030863) (FastLucasMod.eq_one (n := 128030863) (g := 5) (j := 27) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 128030863-1 = 2^1*(3^1*(21338477^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 128030863) (g := 5) (j := 27) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 128030863) (g := 5) (j := 27) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_21338477).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n := 128030863) (g := 5) (j := 27) (by decide) (by decide +kernel)
private theorem prime_4337 : Nat.Prime 4337 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_10739 : Nat.Prime 10739 := by
  apply lucas_primality 10739 (6 : ZMod 10739) (FastLucasMod.eq_one (n := 10739) (g := 6) (j := 14) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 10739-1 = 2^1*(7^1*(13^1*(59^1))) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 10739) (g := 6) (j := 14) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_7).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 10739) (g := 6) (j := 14) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_13).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 10739) (g := 6) (j := 14) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_59).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n := 10739) (g := 6) (j := 14) (by decide) (by decide +kernel)
private theorem prime_11923211009 : Nat.Prime 11923211009 := by
  apply lucas_primality 11923211009 (3 : ZMod 11923211009) (FastLucasMod.eq_one (n := 11923211009) (g := 3) (j := 34) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 11923211009-1 = 2^8*(4337^1*(10739^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 11923211009) (g := 3) (j := 34) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_4337).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 11923211009) (g := 3) (j := 34) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_10739).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n := 11923211009) (g := 3) (j := 34) (by decide) (by decide +kernel)
theorem layer_43 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=2^43*u) (odd : Odd u) : False := by
  have src : 474989023199233∣(257:ℕ)^(2^43)+1 := HighLayerWitnesses.witness (by decide +kernel)
  apply impossible hn rep exp odd src (source_prime (by decide) (by decide) src (by decide)) (by decide) (by decide)
  intro P top close unique sq
  have left := close 101 prime_101 (by decide) (by decide) 474989023199233 top (by decide)
  have right := close 317 prime_317 (by decide) (by decide) 474989023199233 top (by decide)
  exact (by decide : 101≠317) (unique 3 prime_3 (by decide) (by decide) 101 left 317 right (by decide) (by decide))
#print axioms layer_43
theorem layer_45 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=2^45*u) (odd : Odd u) : False := by
  have src : 342625415401046017∣(257:ℕ)^(2^45)+1 := HighLayerWitnesses.witness (by decide +kernel)
  apply impossible hn rep exp odd src (source_prime (by decide) (by decide) src (by decide)) (by decide) (by decide)
  intro P top close unique sq
  have left := close 235541 prime_235541 (by decide) (by decide) 342625415401046017 top (by decide)
  have right := close 11923211009 prime_11923211009 (by decide) (by decide) 342625415401046017 top (by decide)
  exact (by decide : 235541≠11923211009) (unique 3 prime_3 (by decide) (by decide) 235541 left 11923211009 right (by decide) (by decide))
#print axioms layer_45
theorem layer_48 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=2^48*u) (odd : Odd u) : False := by
  have src : 31525197391593473∣(257:ℕ)^(2^48)+1 := HighLayerWitnesses.witness (by decide +kernel)
  apply impossible hn rep exp odd src (source_prime (by decide) (by decide) src (by decide)) (by decide) (by decide)
  intro P top close unique sq
  have right := close 23 prime_23 (by decide) (by decide) 31525197391593473 top (by decide)
  exact (by decide : 31525197391593473≠23) (unique 3 prime_3 (by decide) (by decide) 31525197391593473 top 23 right (by decide) (by decide))
#print axioms layer_48
theorem layer_52 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=2^52*u) (odd : Odd u) : False := by
  have src : 164552523184863182849∣(257:ℕ)^(2^52)+1 := HighLayerWitnesses.witness (by decide +kernel)
  apply impossible hn rep exp odd src (source_prime (by decide) (by decide) src (by decide)) (by decide) (by decide)
  intro P top close unique sq
  exact sq 5 prime_5 (by decide) (by decide) 164552523184863182849 top (by decide)
#print axioms layer_52
theorem layer_91 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=2^91*u) (odd : Odd u) : False := by
  have src : 133697524242821069689105416193∣(257:ℕ)^(2^91)+1 := HighLayerWitnesses.witness (by decide +kernel)
  apply impossible hn rep exp odd src (source_prime (by decide) (by decide) src (by decide)) (by decide) (by decide)
  intro P top close unique sq
  have left := close 4151887 prime_4151887 (by decide) (by decide) 133697524242821069689105416193 top (by decide)
  have right := close 128030863 prime_128030863 (by decide) (by decide) 133697524242821069689105416193 top (by decide)
  exact (by decide : 4151887≠128030863) (unique 13 prime_13 (by decide) (by decide) 4151887 left 128030863 right (by decide) (by decide))
#print axioms layer_91
theorem layer_93 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=2^93*u) (odd : Odd u) : False := by
  have src : 4892339035255822846401338933249∣(257:ℕ)^(2^93)+1 := HighLayerWitnesses.witness (by decide +kernel)
  apply impossible hn rep exp odd src (source_prime (by decide) (by decide) src (by decide)) (by decide) (by decide)
  intro P top close unique sq
  exact sq 5 prime_5 (by decide) (by decide) 4892339035255822846401338933249 top (by decide)
#print axioms layer_93
theorem layer_110 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=2^110*u) (odd : Odd u) : False := by
  have src : 3956530206203538652940238202865713153∣(257:ℕ)^(2^110)+1 := HighLayerWitnesses.witness (by decide +kernel)
  apply impossible hn rep exp odd src (source_prime (by decide) (by decide) src (by decide)) (by decide) (by decide)
  intro P top close unique sq
  exact sq 13 prime_13 (by decide) (by decide) 3956530206203538652940238202865713153 top (by decide)
#print axioms layer_110
theorem layer_118 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=2^118*u) (odd : Odd u) : False := by
  have src : 1917411383919741146663741684454397050881∣(257:ℕ)^(2^118)+1 := HighLayerWitnesses.witness (by decide +kernel)
  apply impossible hn rep exp odd src (source_prime (by decide) (by decide) src (by decide)) (by decide) (by decide)
  intro P top close unique sq
  exact sq 3 prime_3 (by decide) (by decide) 1917411383919741146663741684454397050881 top (by decide)
#print axioms layer_118
theorem layer_161 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=2^161*u) (odd : Odd u) : False := by
  have src : 52614058943912505055332653977786188707613571547137∣(257:ℕ)^(2^161)+1 := HighLayerWitnesses.witness (by decide +kernel)
  apply impossible hn rep exp odd src (source_prime (by decide) (by decide) src (by decide)) (by decide) (by decide)
  intro P top close unique sq
  have left := close 59 prime_59 (by decide) (by decide) 52614058943912505055332653977786188707613571547137 top (by decide)
  have right := close 809 prime_809 (by decide) (by decide) 52614058943912505055332653977786188707613571547137 top (by decide)
  exact (by decide : 59≠809) (unique 3 prime_3 (by decide) (by decide) 59 left 809 right (by decide) (by decide))
#print axioms layer_161
theorem layer_194 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=2^194*u) (odd : Odd u) : False := by
  have src : 17324800789667238908186778808053159308442501026720735255592961∣(257:ℕ)^(2^194)+1 := HighLayerWitnesses.witness (by decide +kernel)
  apply impossible hn rep exp odd src (source_prime (by decide) (by decide) src (by decide)) (by decide) (by decide)
  intro P top close unique sq
  have left := close 19 prime_19 (by decide) (by decide) 17324800789667238908186778808053159308442501026720735255592961 top (by decide)
  have right := close 5654689 prime_5654689 (by decide) (by decide) 17324800789667238908186778808053159308442501026720735255592961 top (by decide)
  exact (by decide : 19≠5654689) (unique 5 prime_5 (by decide) (by decide) 19 left 5654689 right (by decide) (by decide))
#print axioms layer_194
theorem layer_250 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=2^250*u) (odd : Odd u) : False := by
  have src : 141121608757979113172477137979338387696172793811249437423088930509644126748673∣(257:ℕ)^(2^250)+1 := HighLayerWitnesses.witness (by decide +kernel)
  apply impossible hn rep exp odd src (source_prime (by decide) (by decide) src (by decide)) (by decide) (by decide)
  intro P top close unique sq
  have left := close 47 prime_47 (by decide) (by decide) 141121608757979113172477137979338387696172793811249437423088930509644126748673 top (by decide)
  have right := close 11321 prime_11321 (by decide) (by decide) 141121608757979113172477137979338387696172793811249437423088930509644126748673 top (by decide)
  exact (by decide : 47≠11321) (unique 3 prime_3 (by decide) (by decide) 47 left 11321 right (by decide) (by decide))
#print axioms layer_250
end RepeatedValuationCollisions
