import RepeatedIndexCollision

namespace RepeatedMoreHighLayers
open Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_179 : Nat.Prime 179 := by norm_num
private theorem prime_35801 : Nat.Prime 35801 := by
  apply lucas_primality 35801 (3:ZMod 35801) (FastLucasMod.eq_one (n:=35801) (g:=3) (j:=16) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 35801-1=2^3*(5^2*(179^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=35801) (g:=3) (j:=16) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_5).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=35801) (g:=3) (j:=16) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_179).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=35801) (g:=3) (j:=16) (by decide) (by decide +kernel)
private theorem prime_1352523539625729346364243969 : Nat.Prime 1352523539625729346364243969 := by
  apply lucas_primality 1352523539625729346364243969 (3:ZMod 1352523539625729346364243969) (FastLucasMod.eq_one (n:=1352523539625729346364243969) (g:=3) (j:=91) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 1352523539625729346364243969-1=2^75*(35801^1) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=1352523539625729346364243969) (g:=3) (j:=91) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_35801).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=1352523539625729346364243969) (g:=3) (j:=91) (by decide) (by decide +kernel)
private theorem prime_3 : Nat.Prime 3 := by norm_num
theorem excluded_74_1 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=(2^74*1)*u) (odd : Odd u) : False := by
  apply RepeatedIndexCollision.at_exponent hn rep exp odd prime_1352523539625729346364243969 (by decide) (by decide)
    (by rw [Nat.mul_comm (2^74) 1,pow_mul]; exact HighLayerWitnesses.witness (by decide +kernel))
  intro P m1352523539625729346364243969 m5 closed unique
  have eq := unique 3 prime_3 (by decide) (by decide) 5 m5 1352523539625729346364243969 m1352523539625729346364243969 (by decide) (by decide)
  exact (by decide : 5≠1352523539625729346364243969) eq
#print axioms excluded_74_1
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_2003 : Nat.Prime 2003 := by
  apply lucas_primality 2003 (5:ZMod 2003) (FastLucasMod.eq_one (n:=2003) (g:=5) (j:=11) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 2003-1=2^1*(7^1*(11^1*(13^1))) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=2003) (g:=5) (j:=11) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_7).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=2003) (g:=5) (j:=11) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_11).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=2003) (g:=5) (j:=11) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_13).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=2003) (g:=5) (j:=11) (by decide) (by decide +kernel)
private theorem prime_4007 : Nat.Prime 4007 := by
  apply lucas_primality 4007 (5:ZMod 4007) (FastLucasMod.eq_one (n:=4007) (g:=5) (j:=12) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 4007-1=2^1*(2003^1) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=4007) (g:=5) (j:=12) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2003).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=4007) (g:=5) (j:=12) (by decide) (by decide +kernel)
private theorem prime_20971977780246246741981872381514404069377 : Nat.Prime 20971977780246246741981872381514404069377 := by
  apply lucas_primality 20971977780246246741981872381514404069377 (10:ZMod 20971977780246246741981872381514404069377) (FastLucasMod.eq_one (n:=20971977780246246741981872381514404069377) (g:=10) (j:=134) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 20971977780246246741981872381514404069377-1=2^116*(3^2*(7^1*(4007^1))) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=20971977780246246741981872381514404069377) (g:=10) (j:=134) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=20971977780246246741981872381514404069377) (g:=10) (j:=134) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_7).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=20971977780246246741981872381514404069377) (g:=10) (j:=134) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_4007).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=20971977780246246741981872381514404069377) (g:=10) (j:=134) (by decide) (by decide +kernel)
private theorem prime_419 : Nat.Prime 419 := by norm_num
theorem excluded_115_1 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=(2^115*1)*u) (odd : Odd u) : False := by
  apply RepeatedIndexCollision.at_exponent hn rep exp odd prime_20971977780246246741981872381514404069377 (by decide) (by decide)
    (by rw [Nat.mul_comm (2^115) 1,pow_mul]; exact HighLayerWitnesses.witness (by decide +kernel))
  intro P m20971977780246246741981872381514404069377 m5 closed unique
  have m419 := closed 419 prime_419 (by decide) (by decide) 20971977780246246741981872381514404069377 m20971977780246246741981872381514404069377 (by decide)
  have eq := unique 3 prime_3 (by decide) (by decide) 5 m5 419 m419 (by decide) (by decide)
  exact (by decide : 5≠419) eq
#print axioms excluded_115_1
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_66936944397017805147880419027903124875509761 : Nat.Prime 66936944397017805147880419027903124875509761 := by
  apply lucas_primality 66936944397017805147880419027903124875509761 (7:ZMod 66936944397017805147880419027903124875509761) (FastLucasMod.eq_one (n:=66936944397017805147880419027903124875509761) (g:=7) (j:=146) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 66936944397017805147880419027903124875509761-1=2^129*(3^1*(5^1*(79^1*(83^1)))) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=66936944397017805147880419027903124875509761) (g:=7) (j:=146) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=66936944397017805147880419027903124875509761) (g:=7) (j:=146) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_5).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=66936944397017805147880419027903124875509761) (g:=7) (j:=146) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_79).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=66936944397017805147880419027903124875509761) (g:=7) (j:=146) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_83).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=66936944397017805147880419027903124875509761) (g:=7) (j:=146) (by decide) (by decide +kernel)
theorem excluded_128_1 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=(2^128*1)*u) (odd : Odd u) : False := by
  apply RepeatedIndexCollision.at_exponent hn rep exp odd prime_66936944397017805147880419027903124875509761 (by decide) (by decide)
    (by rw [Nat.mul_comm (2^128) 1,pow_mul]; exact HighLayerWitnesses.witness (by decide +kernel))
  intro P m66936944397017805147880419027903124875509761 m5 closed unique
  have m13 := closed 13 prime_13 (by decide) (by decide) 66936944397017805147880419027903124875509761 m66936944397017805147880419027903124875509761 (by decide)
  have eq := unique 7 prime_7 (by decide) (by decide) 66936944397017805147880419027903124875509761 m66936944397017805147880419027903124875509761 13 m13 (by decide) (by decide)
  exact (by decide : 66936944397017805147880419027903124875509761≠13) eq
#print axioms excluded_128_1
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_244437074324519252090426662004106649944457217 : Nat.Prime 244437074324519252090426662004106649944457217 := by
  apply lucas_primality 244437074324519252090426662004106649944457217 (3:ZMod 244437074324519252090426662004106649944457217) (FastLucasMod.eq_one (n:=244437074324519252090426662004106649944457217) (g:=3) (j:=148) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 244437074324519252090426662004106649944457217-1=2^137*(23^1*(61^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=244437074324519252090426662004106649944457217) (g:=3) (j:=148) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_23).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=244437074324519252090426662004106649944457217) (g:=3) (j:=148) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_61).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=244437074324519252090426662004106649944457217) (g:=3) (j:=148) (by decide) (by decide +kernel)
theorem excluded_134_1 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=(2^134*1)*u) (odd : Odd u) : False := by
  apply RepeatedIndexCollision.at_exponent hn rep exp odd prime_244437074324519252090426662004106649944457217 (by decide) (by decide)
    (by rw [Nat.mul_comm (2^134) 1,pow_mul]; exact HighLayerWitnesses.witness (by decide +kernel))
  intro P m244437074324519252090426662004106649944457217 m5 closed unique
  have eq := unique 3 prime_3 (by decide) (by decide) 5 m5 244437074324519252090426662004106649944457217 m244437074324519252090426662004106649944457217 (by decide) (by decide)
  exact (by decide : 5≠244437074324519252090426662004106649944457217) eq
#print axioms excluded_134_1
private theorem prime_52614058943912505055332653977786188707613571547137 : Nat.Prime 52614058943912505055332653977786188707613571547137 := by
  apply lucas_primality 52614058943912505055332653977786188707613571547137 (5:ZMod 52614058943912505055332653977786188707613571547137) (FastLucasMod.eq_one (n:=52614058943912505055332653977786188707613571547137) (g:=5) (j:=166) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 52614058943912505055332653977786188707613571547137-1=2^162*(3^2) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=52614058943912505055332653977786188707613571547137) (g:=5) (j:=166) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=52614058943912505055332653977786188707613571547137) (g:=5) (j:=166) (by decide) (by decide +kernel)
private theorem prime_59 : Nat.Prime 59 := by norm_num
theorem excluded_161_1 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=(2^161*1)*u) (odd : Odd u) : False := by
  apply RepeatedIndexCollision.at_exponent hn rep exp odd prime_52614058943912505055332653977786188707613571547137 (by decide) (by decide)
    (by rw [Nat.mul_comm (2^161) 1,pow_mul]; exact HighLayerWitnesses.witness (by decide +kernel))
  intro P m52614058943912505055332653977786188707613571547137 m5 closed unique
  have m59 := closed 59 prime_59 (by decide) (by decide) 52614058943912505055332653977786188707613571547137 m52614058943912505055332653977786188707613571547137 (by decide)
  have eq := unique 3 prime_3 (by decide) (by decide) 5 m5 59 m59 (by decide) (by decide)
  exact (by decide : 5≠59) eq
#print axioms excluded_161_1
private theorem prime_8124678751773454833140160338876918118352258336565800575283757057 : Nat.Prime 8124678751773454833140160338876918118352258336565800575283757057 := by
  apply lucas_primality 8124678751773454833140160338876918118352258336565800575283757057 (3:ZMod 8124678751773454833140160338876918118352258336565800575283757057) (FastLucasMod.eq_one (n:=8124678751773454833140160338876918118352258336565800575283757057) (g:=3) (j:=213) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 8124678751773454833140160338876918118352258336565800575283757057-1=2^206*(79^1) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=8124678751773454833140160338876918118352258336565800575283757057) (g:=3) (j:=213) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_79).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=8124678751773454833140160338876918118352258336565800575283757057) (g:=3) (j:=213) (by decide) (by decide +kernel)
theorem excluded_205_1 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=(2^205*1)*u) (odd : Odd u) : False := by
  apply RepeatedIndexCollision.at_exponent hn rep exp odd prime_8124678751773454833140160338876918118352258336565800575283757057 (by decide) (by decide)
    (by rw [Nat.mul_comm (2^205) 1,pow_mul]; exact HighLayerWitnesses.witness (by decide +kernel))
  intro P m8124678751773454833140160338876918118352258336565800575283757057 m5 closed unique
  have eq := unique 3 prime_3 (by decide) (by decide) 5 m5 8124678751773454833140160338876918118352258336565800575283757057 m8124678751773454833140160338876918118352258336565800575283757057 (by decide) (by decide)
  exact (by decide : 5≠8124678751773454833140160338876918118352258336565800575283757057) eq
#print axioms excluded_205_1
private theorem prime_141121608757979113172477137979338387696172793811249437423088930509644126748673 : Nat.Prime 141121608757979113172477137979338387696172793811249437423088930509644126748673 := by
  apply lucas_primality 141121608757979113172477137979338387696172793811249437423088930509644126748673 (5:ZMod 141121608757979113172477137979338387696172793811249437423088930509644126748673) (FastLucasMod.eq_one (n:=141121608757979113172477137979338387696172793811249437423088930509644126748673) (g:=5) (j:=257) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 141121608757979113172477137979338387696172793811249437423088930509644126748673-1=2^251*(3^1*(13^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=141121608757979113172477137979338387696172793811249437423088930509644126748673) (g:=5) (j:=257) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=141121608757979113172477137979338387696172793811249437423088930509644126748673) (g:=5) (j:=257) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_13).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=141121608757979113172477137979338387696172793811249437423088930509644126748673) (g:=5) (j:=257) (by decide) (by decide +kernel)
private theorem prime_47 : Nat.Prime 47 := by norm_num
theorem excluded_250_1 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=(2^250*1)*u) (odd : Odd u) : False := by
  apply RepeatedIndexCollision.at_exponent hn rep exp odd prime_141121608757979113172477137979338387696172793811249437423088930509644126748673 (by decide) (by decide)
    (by rw [Nat.mul_comm (2^250) 1,pow_mul]; exact HighLayerWitnesses.witness (by decide +kernel))
  intro P m141121608757979113172477137979338387696172793811249437423088930509644126748673 m5 closed unique
  have m47 := closed 47 prime_47 (by decide) (by decide) 141121608757979113172477137979338387696172793811249437423088930509644126748673 m141121608757979113172477137979338387696172793811249437423088930509644126748673 (by decide)
  have eq := unique 3 prime_3 (by decide) (by decide) 5 m5 47 m47 (by decide) (by decide)
  exact (by decide : 5≠47) eq
#print axioms excluded_250_1
private theorem prime_617 : Nat.Prime 617 := by norm_num
private theorem prime_375079525061976486025802313189392305513704797828176197064812978997632605186162689 : Nat.Prime 375079525061976486025802313189392305513704797828176197064812978997632605186162689 := by
  apply lucas_primality 375079525061976486025802313189392305513704797828176197064812978997632605186162689 (11:ZMod 375079525061976486025802313189392305513704797828176197064812978997632605186162689) (FastLucasMod.eq_one (n:=375079525061976486025802313189392305513704797828176197064812978997632605186162689) (g:=11) (j:=268) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 375079525061976486025802313189392305513704797828176197064812978997632605186162689-1=2^254*(3^1*(7^1*(617^1))) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=375079525061976486025802313189392305513704797828176197064812978997632605186162689) (g:=11) (j:=268) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=375079525061976486025802313189392305513704797828176197064812978997632605186162689) (g:=11) (j:=268) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_7).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=375079525061976486025802313189392305513704797828176197064812978997632605186162689) (g:=11) (j:=268) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_617).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=375079525061976486025802313189392305513704797828176197064812978997632605186162689) (g:=11) (j:=268) (by decide) (by decide +kernel)
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_37 : Nat.Prime 37 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
theorem excluded_251_1 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=(2^251*1)*u) (odd : Odd u) : False := by
  apply RepeatedIndexCollision.at_exponent hn rep exp odd prime_375079525061976486025802313189392305513704797828176197064812978997632605186162689 (by decide) (by decide)
    (by rw [Nat.mul_comm (2^251) 1,pow_mul]; exact HighLayerWitnesses.witness (by decide +kernel))
  intro P m375079525061976486025802313189392305513704797828176197064812978997632605186162689 m5 closed unique
  have m73 := closed 73 prime_73 (by decide) (by decide) 375079525061976486025802313189392305513704797828176197064812978997632605186162689 m375079525061976486025802313189392305513704797828176197064812978997632605186162689 (by decide)
  have m37 := closed 37 prime_37 (by decide) (by decide) 73 m73 (by decide)
  have m19 := closed 19 prime_19 (by decide) (by decide) 37 m37 (by decide)
  have eq := unique 5 prime_5 (by decide) (by decide) 375079525061976486025802313189392305513704797828176197064812978997632605186162689 m375079525061976486025802313189392305513704797828176197064812978997632605186162689 19 m19 (by decide) (by decide)
  exact (by decide : 375079525061976486025802313189392305513704797828176197064812978997632605186162689≠19) eq
#print axioms excluded_251_1
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_3961223288054025683671715294382331520575532695254753242552523741733234519051245453313 : Nat.Prime 3961223288054025683671715294382331520575532695254753242552523741733234519051245453313 := by
  apply lucas_primality 3961223288054025683671715294382331520575532695254753242552523741733234519051245453313 (5:ZMod 3961223288054025683671715294382331520575532695254753242552523741733234519051245453313) (FastLucasMod.eq_one (n:=3961223288054025683671715294382331520575532695254753242552523741733234519051245453313) (g:=5) (j:=282) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 3961223288054025683671715294382331520575532695254753242552523741733234519051245453313-1=2^273*(3^2*(29^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=3961223288054025683671715294382331520575532695254753242552523741733234519051245453313) (g:=5) (j:=282) (by decide) (by decide +kernel)
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=3961223288054025683671715294382331520575532695254753242552523741733234519051245453313) (g:=5) (j:=282) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_29).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=3961223288054025683671715294382331520575532695254753242552523741733234519051245453313) (g:=5) (j:=282) (by decide) (by decide +kernel)
theorem excluded_271_1 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=(2^271*1)*u) (odd : Odd u) : False := by
  apply RepeatedIndexCollision.at_exponent hn rep exp odd prime_3961223288054025683671715294382331520575532695254753242552523741733234519051245453313 (by decide) (by decide)
    (by rw [Nat.mul_comm (2^271) 1,pow_mul]; exact HighLayerWitnesses.witness (by decide +kernel))
  intro P m3961223288054025683671715294382331520575532695254753242552523741733234519051245453313 m5 closed unique
  have m11 := closed 11 prime_11 (by decide) (by decide) 3961223288054025683671715294382331520575532695254753242552523741733234519051245453313 m3961223288054025683671715294382331520575532695254753242552523741733234519051245453313 (by decide)
  have eq := unique 3 prime_3 (by decide) (by decide) 5 m5 11 m11 (by decide) (by decide)
  exact (by decide : 5≠11) eq
#print axioms excluded_271_1
private theorem prime_113280767814634127735302240287912889689604250402588159170351343537206450093054480507816015482794132467319055472132097 : Nat.Prime 113280767814634127735302240287912889689604250402588159170351343537206450093054480507816015482794132467319055472132097 := by
  apply lucas_primality 113280767814634127735302240287912889689604250402588159170351343537206450093054480507816015482794132467319055472132097 (3:ZMod 113280767814634127735302240287912889689604250402588159170351343537206450093054480507816015482794132467319055472132097) (FastLucasMod.eq_one (n:=113280767814634127735302240287912889689604250402588159170351343537206450093054480507816015482794132467319055472132097) (g:=3) (j:=386) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 113280767814634127735302240287912889689604250402588159170351343537206450093054480507816015482794132467319055472132097-1=2^381*(23^1) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n:=113280767814634127735302240287912889689604250402588159170351343537206450093054480507816015482794132467319055472132097) (g:=3) (j:=386) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_23).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n:=113280767814634127735302240287912889689604250402588159170351343537206450093054480507816015482794132467319055472132097) (g:=3) (j:=386) (by decide) (by decide +kernel)
theorem excluded_374_1 {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q : ℕ,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=(2^374*1)*u) (odd : Odd u) : False := by
  apply RepeatedIndexCollision.at_exponent hn rep exp odd prime_113280767814634127735302240287912889689604250402588159170351343537206450093054480507816015482794132467319055472132097 (by decide) (by decide)
    (by rw [Nat.mul_comm (2^374) 1,pow_mul]; exact HighLayerWitnesses.witness (by decide +kernel))
  intro P m113280767814634127735302240287912889689604250402588159170351343537206450093054480507816015482794132467319055472132097 m5 closed unique
  have eq := unique 3 prime_3 (by decide) (by decide) 5 m5 113280767814634127735302240287912889689604250402588159170351343537206450093054480507816015482794132467319055472132097 m113280767814634127735302240287912889689604250402588159170351343537206450093054480507816015482794132467319055472132097 (by decide) (by decide)
  exact (by decide : 5≠113280767814634127735302240287912889689604250402588159170351343537206450093054480507816015482794132467319055472132097) eq
#print axioms excluded_374_1
end RepeatedMoreHighLayers
