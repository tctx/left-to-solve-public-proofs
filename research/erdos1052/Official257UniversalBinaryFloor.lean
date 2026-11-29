import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R4
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2
import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Induction
/-! The 257-exponent divisibility and the three-adic supply argument use @adammcarter’s public balance lemmas. The large-exponent 5 requirement is @jacklarmer’s PR 40289. The Fermat prime and the exceptional 2 modulo 4 bound are @aroth01’s PR 33850. -/
namespace Fixed257RepeatedResidues
open Finset
set_option maxHeartbeats 2000000 in
private theorem residue_factor (w : ℕ) : w%3=2 → ∃ p : ℕ, p.Prime ∧ p∣w ∧ p%3=2 := by
  induction w using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a prime ih =>
    intro rem
    by_cases hp : p%3=2
    · exact ⟨p,prime,dvd_mul_right _ _,hp⟩
    have ha : a%3=2 := by
      by_contra hn
      have small := Nat.mul_le_mul (show p%3≤1 by omega) (show a%3≤1 by omega)
      rw [Nat.mul_mod] at rem
      omega
    obtain ⟨q,hq,dq,rq⟩ := ih ha
    exact ⟨q,hq,dvd_mul_of_dvd_right dq _,rq⟩



set_option maxHeartbeats 2000000 in
theorem exponent_multiple {a e : ℕ} {P : Finset ℕ} (even : Even e)
    (pr : ∀ p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    1024∣e := by
  by_cases ez : e=0
  · simp [ez]
  have hz : Nat.Prime 257 := by norm_num
  have pp : ∀ p∈P,p.Prime ∧ p≠2 := fun p h => ⟨(pr p h).1,(pr p h).2.1⟩
  have core (r : ℕ) (rp : r.Prime) (rd : r∣257^e) : r∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp hz).mp (rp.dvd_of_dvd_pow rd))
  obtain ⟨shift,_,own,_,_,square,root,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts pp core bal
  have notz : ¬257∣1+257^e := by
    have d := dvd_pow_self 257 ez
    omega
  have rem4 : (1+257^e)%4=2 := by
    have h := (show (257:ℕ) ≡ 1 [MOD 4] by decide).pow e
    simp only [one_pow] at h
    rw [Nat.add_mod,show 257^e%4=1%4 from h]
  have rem3 : (1+257^e)%3=2 := by
    obtain ⟨i,ei⟩ := even
    have h := (show (257:ℕ)^2 ≡ 1 [MOD 3] by decide).pow i
    simp only [one_pow] at h
    change (257^2)^i%3=1%3 at h
    rw [show e=2*i by omega,pow_mul,Nat.add_mod,h] <;> decide
  have roots (p : ℕ) (hp : p.Prime) (p2 : p≠2) (r : p%3=2) : ¬p∣1+257^e := by
    intro dp
    have pz : p≠257 := fun h => notz (h ▸ dp)
    have two : 2∣1+257^e := by omega
    obtain ⟨y,eq⟩ := ((Nat.coprime_primes Nat.prime_two hp).mpr p2.symm).mul_dvd_of_dvd_of_dvd two dp
    have yr : y%3=2 := by
      rw [eq,Nat.mul_mod,Nat.mul_mod 2 p,r] at rem3
      norm_num at rem3
      omega
    obtain ⟨q,qp,dq,qr⟩ := residue_factor y yr
    have qd : q∣1+257^e := eq ▸ dvd_mul_of_dvd_right dq _
    have q2 : q≠2 := by
      intro h
      obtain ⟨t,et⟩ := h ▸ dq
      have four : 4∣1+257^e := ⟨p*t,by rw [eq,et]; ring⟩
      omega
    have qz : q≠257 := fun h => notz (h ▸ qd)
    have same := own 3 (by decide) (by decide) (by decide)
      q (root q qp q2 (by simpa using qz) qd) p (root p hp p2 (by simpa using pz) dp) (by omega) (by omega)
    subst q
    have dbl : p*p∣1+257^e := eq ▸ Nat.mul_dvd_mul (dvd_mul_left p 2) dq
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.S_sq pp core bal hp p2 (by simpa using pz) ((dvd_mul_of_dvd_right dbl _).mul_right _)
  have lift (k p : ℕ) (fv : p∣257^k+1) (u : ℕ) (ou : Odd u) (split : e=k*u) : p∣1+257^e := by
    rw [split,pow_mul,Nat.add_comm 1]
    exact fv.trans (by simpa using ou.nat_add_dvd_pow_add_pow ((257:ℕ)^k) 1)
  have d2 : 2∣e := even.two_dvd
  have d4 : 4∣e := by
    by_contra bad
    obtain ⟨u,hu⟩ := d2
    have ou : Odd u := Nat.odd_iff.mpr (by omega)
    have dv := lift 2 5 (by decide +kernel) u ou hu
    exact roots 5 (by norm_num) (by decide) (by decide) dv
  have d8 : 8∣e := by
    by_contra bad
    obtain ⟨u,hu⟩ := d4
    have ou : Odd u := Nat.odd_iff.mpr (by omega)
    have dv := lift 4 17 (by decide +kernel) u ou hu
    exact roots 17 (by norm_num) (by decide) (by decide) dv
  have d16 : 16∣e := by
    by_contra bad
    obtain ⟨u,hu⟩ := d8
    have ou : Odd u := Nat.odd_iff.mpr (by omega)
    have dv := lift 8 1601 (by decide +kernel) u ou hu
    exact roots 1601 (by norm_num) (by decide) (by decide) dv
  have d32 : 32∣e := by
    by_contra bad
    obtain ⟨u,hu⟩ := d16
    have ou : Odd u := Nat.odd_iff.mpr (by omega)
    have dv := lift 16 97 (by decide +kernel) u ou hu
    have rp := root 97 (by norm_num) (by decide) (by decide) dv
    exact square 7 (by decide) (by decide) (by decide) 97 rp (by decide)
  have d64 : 64∣e := by
    by_contra bad
    obtain ⟨u,hu⟩ := d32
    have ou : Odd u := Nat.odd_iff.mpr (by omega)
    have dv := lift 32 80897 (by decide +kernel) u ou hu
    exact roots 80897 (by norm_num) (by decide) (by decide) dv
  have d128 : 128∣e := by
    by_contra bad
    obtain ⟨u,hu⟩ := d64
    have ou : Odd u := Nat.odd_iff.mpr (by omega)
    have dv := lift 64 769 (by decide +kernel) u ou hu
    have rp := root 769 (by norm_num) (by decide) (by decide) dv
    have r5 := shift 5 (by decide) (by decide) (by decide) 769 rp (by decide)
    have r11 := shift 11 (by decide) (by decide) (by decide) 769 rp (by decide)
    exact (by decide : (5:ℕ)≠11) (own 3 (by decide) (by decide) (by decide) 5 r5 11 r11 (by decide) (by decide))
  have d256 : 256∣e := by
    by_contra bad
    obtain ⟨u,hu⟩ := d128
    have ou : Odd u := Nat.odd_iff.mpr (by omega)
    have dv := lift 128 19978241 (by decide +kernel) u ou hu
    exact roots 19978241 (by norm_num) (by decide) (by decide) dv
  have d512 : 512∣e := by
    by_contra bad
    obtain ⟨u,hu⟩ := d256
    have ou : Odd u := Nat.odd_iff.mpr (by omega)
    have dv := lift 256 25601 (by decide +kernel) u ou hu
    exact roots 25601 (by norm_num) (by decide) (by decide) dv
  have d1024 : 1024∣e := by
    by_contra bad
    obtain ⟨u,hu⟩ := d512
    have ou : Odd u := Nat.odd_iff.mpr (by omega)
    have dv := lift 512 40961 (by decide +kernel) u ou hu
    exact roots 40961 (by norm_num) (by decide) (by decide) dv
  exact d1024
end Fixed257RepeatedResidues
namespace Fixed257RepeatedResidues
open Finset
set_option maxHeartbeats 2000000 in
/-- The repeated exponent cannot be odd: its own source contains both
3 and 43, whereas 43 forces 11 and supplies 3 a second time through 11. -/
theorem even_exponent {a e : ℕ} {P : Finset ℕ}
    (pr : ∀ p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : Even e := by
  by_contra ne
  have oe : Odd e := Nat.not_even_iff_odd.mp ne
  have base : 258 ∣ 1+257^e := by
    simpa only [one_pow,show (257:ℕ)+1=258 by decide,Nat.add_comm 1] using
      oe.nat_add_dvd_pow_add_pow (257:ℕ) 1
  have hz : Nat.Prime 257 := by norm_num
  have core (r : ℕ) (rp : r.Prime) (rd : r∣257^e) : r∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp hz).mp (rp.dvd_of_dvd_pow rd))
  obtain ⟨shift,_,_,_,_,_,root,noshift⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts (fun q h => ⟨(pr q h).1,(pr q h).2.1⟩) core bal
  have r43 := root 43 (by decide) (by decide) (by decide) ((by decide : 43∣258).trans base)
  have r11 := shift 11 (by decide) (by decide) (by decide) 43 r43 (by decide)
  exact noshift 3 (by decide) (by decide) (by decide) ((by decide : 3∣258).trans base) 11 r11 (by decide)
end Fixed257RepeatedResidues

namespace Fixed257RepeatedResidues
open Finset
set_option maxHeartbeats 2000000 in
theorem unconditional_1024 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    1024∣e := exponent_multiple (even_exponent pr bal) pr bal
end Fixed257RepeatedResidues


namespace Fixed257RepeatedResidues
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
set_option maxHeartbeats 2000000 in
/-- The actual unitary-perfect predicate with unique repeated odd prime 257
forces the 257 exponent to be a multiple of 1024. -/
theorem official_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) :
    1024 ∣ n.factorization 257 := by
  obtain ⟨zd,simple⟩ := simple_of_unique_repeated hn.2.ne' rep
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨pr,bal⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz,zd,hn.2.ne'⟩) (by decide) simple
  apply unconditional_1024 (P := (n.primeFactors.erase 2).filter (fun p => p∉({257}:Finset ℕ))) _ bal
  intro p hp
  exact ⟨(pr p hp).1,(pr p hp).2,by simpa using (mem_filter.mp hp).2⟩
end Fixed257RepeatedResidues

namespace Fixed257BinaryExponent
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (exists_fermat_prime amod4_dead_mid)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2 (five_mem)

private theorem reduce_seed {p k a : ℕ} (cycle : 2^k ≡ 1 [MOD p])
    (dv : p ∣ 2^a+1) : p ∣ 2^(a%k)+1 := by
  have eq : 2^a ≡ 2^(a%k) [MOD p] := calc
    2^a = 2^(a%k) * (2^k)^(a/k) := by rw [←pow_mul, ←pow_add, Nat.mod_add_div]
    _ ≡ 2^(a%k) * 1^(a/k) [MOD p] := (cycle.pow _).mul_left _
    _ = _ := by simp
  exact ((eq.add_right 1).dvd_iff (dvd_refl p)).mp dv

set_option maxRecDepth 20000 in
/-- When 257 is the unique repeated odd prime, every binary exponent at
least eleven is eight modulo sixteen. -/
theorem residue_of_eleven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=257)
    (large : 11 ≤ padicValNat 2 n) : padicValNat 2 n % 16 = 8 := by
  let a := padicValNat 2 n
  let e := n.factorization 257
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257}:Finset ℕ))
  change 11 ≤ a at large
  change a%16=8
  obtain ⟨hz,_,hzsq⟩ := (rep 257).mpr rfl
  have he : 2 ≤ e := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp hzsq
  obtain ⟨zd,simple⟩ := simple_of_unique_repeated hn.2.ne' rep
  obtain ⟨ordinary,bal⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz,zd,hn.2.ne'⟩) (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at bal
  change (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p) at bal
  change ∀ p∈P,p.Prime ∧ p≠2 at ordinary
  have h5 := five_mem ordinary bal large he
  have core (r : ℕ) (pr : r.Prime) (div : r∣257^e) : r∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr hz).mp (pr.dvd_of_dvd_pow div))
  obtain ⟨shift,seed,unique,sep,_,_,_,_⟩ := facts ordinary core bal
  have pinned (q : ℕ) (mem : q∈P) (rd : 3∣q+1) : q=5 :=
    unique 3 (by decide) (by decide) (by decide) q mem 5 h5 rd (by decide)
  have even : Even a := by
    by_contra h
    have odd := Nat.not_even_iff_odd.mp h
    have dv : 3∣2^a+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
    exact sep 3 (by decide) (by decide) (by decide) dv 5 h5 (by decide)
  obtain ⟨q,_,_,prime,q2,q3,qd,_⟩ := exists_fermat_prime (by omega : a≠0) even
  by_cases q257 : q=257
  · have dv : 257∣2^(a%16)+1 := reduce_seed (by decide : 2^16 ≡ 1 [MOD 257]) (q257 ▸ qd)
    have tab : ∀ t : Fin 16, 257∣2^t.val+1 → t.val=8 := by decide
    exact tab ⟨a%16,Nat.mod_lt _ (by decide)⟩ dv
  · have qm := seed q prime q2 (by simpa using q257) qd
    have q5 := pinned q qm (by omega)
    have dv : 5∣2^(a%4)+1 := reduce_seed (by decide : 2^4 ≡ 1 [MOD 5]) (q5 ▸ qd)
    have tab : ∀ t : Fin 4, 5∣2^t.val+1 → t.val=2 := by decide
    have a4 : a % 4 = 2 := tab ⟨a%4,Nat.mod_lt _ (by decide)⟩ dv
    have power := Fixed257RepeatedResidues.official_exponent hn rep
    have ed : 8∣n.factorization 257 := (by decide : 8∣1024).trans power
    have endA : a≤21 := amod4_dead_mid hn hz rep (Nat.mod_eq_zero_of_dvd ed) (by decide) a4
    have split : a=14 ∨ a=18 := by omega
    exfalso
    rcases split with h14|h18
    · have rd : 29∣2^a+1 := by rw [h14]; decide
      have mm := seed 29 (by norm_num) (by decide) (by decide) rd
      have := pinned 29 mm (by decide)
      omega
    · have rd : 109∣2^a+1 := by rw [h18]; decide
      have mm := seed 109 (by norm_num) (by decide) (by decide) rd
      have sm := shift 11 (by norm_num) (by decide) (by decide) 109 mm (by decide)
      have := pinned 11 sm (by decide)
      omega
end Fixed257BinaryExponent
namespace Fixed257BinaryExponent
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (balance_q)

private theorem saturated {a e : ℕ} {P S : Finset ℕ}
    (pp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (bal : (2^a+1)*(1+257^e)*(∏ p∈P,(p+1)) = 2^(a+1)*257^e*(∏ p∈P,p))
    (sub : S ⊆ P) (sat : (1+1/(2:ℚ)^a)*(∏ p∈S, (1+1/(p:ℚ))) = 2) : False := by
  let B := 1+1/(2:ℚ)^a
  let U := ∏ p∈S,(1+1/(p:ℚ))
  let V := ∏ p∈P,(1+1/(p:ℚ))
  let K := ((257^e:ℕ):ℚ)
  change B*U=2 at sat
  have hK : (0:ℚ)<K := by dsimp [K]; positivity
  have extra : (1:ℚ)<((1+257^e:ℕ):ℚ)/K := by
    rw [lt_div_iff₀ hK,one_mul,Nat.cast_add,Nat.cast_one]; dsimp [K]; linarith
  have positive : 0 ≤ B := by dsimp [B]; positivity
  have lim : U ≤ V := Finset.prod_le_prod_of_subset_of_one_le sub
    (fun _ _ => by positivity) (fun p _ _ => le_add_of_nonneg_right (by positivity))
  have hv : 2 ≤ B*V := sat ▸ (mul_le_mul_of_nonneg_left lim positive)
  have eq := balance_q pp (by positivity : 0 < (257:ℕ)^e) bal
  change B * (((1+257^e:ℕ):ℚ)/K) * V = 2 at eq
  have bad := mul_lt_mul_of_pos_left extra (by linarith : 0 < B*V)
  nlinarith

private theorem small_residue {a e : ℕ} {P : Finset ℕ}
    (pp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (bal : (2^a+1)*(1+257^e)*(∏ p∈P,(p+1)) = 2^(a+1)*257^e*(∏ p∈P,p))
    (small : a ≤ 10) : a % 16 = 8 := by
  have core (r : ℕ) (pr : r.Prime) (dv : r ∣ 257^e) : r∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp (pr.dvd_of_dvd_pow dv))
  obtain ⟨shift,seed,_,sep,seedSq,shiftSq,_,_⟩ := facts pp core bal
  interval_cases a
  · exact (saturated (S:=∅) pp bal (empty_subset _) (by norm_num)).elim
  · have m3 := seed 3 (by decide) (by decide) (by decide) (by decide)
    exact (saturated (S:={3}) pp bal (by simpa using m3) (by norm_num)).elim
  · have m5 := seed 5 (by decide) (by decide) (by decide) (by decide)
    have m3 := shift 3 (by decide) (by decide) (by decide) 5 m5 (by decide)
    exact (saturated (S:={3,5}) pp bal (by simp [insert_subset_iff, m3, m5]) (by norm_num)).elim
  · exact (seedSq 3 (by decide) (by decide) (by decide) (by decide)).elim
  · have m17 := seed 17 (by decide) (by decide) (by decide) (by decide)
    exact (shiftSq 3 (by decide) (by decide) (by decide) 17 m17 (by decide)).elim
  · have m11 := seed 11 (by decide) (by decide) (by decide) (by decide)
    exact (sep 3 (by decide) (by decide) (by decide) (by decide) 11 m11 (by decide)).elim
  · have m5 := seed 5 (by decide) (by decide) (by decide) (by decide)
    have m13 := seed 13 (by decide) (by decide) (by decide) (by decide)
    have m3 := shift 3 (by decide) (by decide) (by decide) 5 m5 (by decide)
    have m7 := shift 7 (by decide) (by decide) (by decide) 13 m13 (by decide)
    exact (saturated (S:={3,5,7,13}) pp bal (by simp [insert_subset_iff, m3, m5, m7, m13]) (by norm_num)).elim
  · have m43 := seed 43 (by decide) (by decide) (by decide) (by decide)
    have m11 := shift 11 (by decide) (by decide) (by decide) 43 m43 (by decide)
    exact (sep 3 (by decide) (by decide) (by decide) (by decide) 11 m11 (by decide)).elim
  · decide
  · exact (seedSq 3 (by decide) (by decide) (by decide) (by decide)).elim
  · exact (seedSq 5 (by decide) (by decide) (by decide) (by decide)).elim

/-- Every unitary-perfect integer with sole repeated odd prime 257 has
binary exponent congruent to eight modulo sixteen. -/
theorem residue {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=257) : padicValNat 2 n % 16 = 8 := by
  by_cases large : 11 ≤ padicValNat 2 n
  · exact residue_of_eleven hn rep large
  obtain ⟨hz,_,_⟩ := (rep 257).mpr rfl
  obtain ⟨zd,simple⟩ := simple_of_unique_repeated hn.2.ne' rep
  obtain ⟨ordinary,bal⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz,zd,hn.2.ne'⟩) (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at bal
  exact small_residue ordinary bal (by omega)
end Fixed257BinaryExponent

namespace Fixed257BinaryExponent
/-- @CBaquero's restrictions give a lower bound of 1208 once the
now-unconditional congruences for the two exponents are supplied. -/
theorem binary_floor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=257) : 1208 ≤ padicValNat 2 n := by
  have ed : 32 ∣ n.factorization 257 :=
    (by decide : 32 ∣ 1024).trans (Fixed257RepeatedResidues.official_exponent hn rep)
  exact (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R4.restrict_exponent
    hn rep (Nat.mod_eq_zero_of_dvd ed) (residue hn rep)).1
end Fixed257BinaryExponent
