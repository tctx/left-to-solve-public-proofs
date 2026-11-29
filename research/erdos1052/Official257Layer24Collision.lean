import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic
/-! The original supply and balance arguments are due to the cited project reductions. The modular witness uses the repeated-squaring and Lucas checks from the public fixed-257 work. -/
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

namespace HighLayerWitnesses

def residue (z p : ℕ) : ℕ → ℕ
  | 0 => z % p
  | t+1 => let x := residue z p t; (x*x)%p

theorem correct (z p t : ℕ) : residue z p t = z^(2^t)%p := by
  induction t with
  | zero => simp [residue]
  | succ t ih =>
    rw [residue,ih,pow_succ,pow_mul,pow_two,← Nat.mul_mod]

theorem witness {z p t : ℕ} (h : (residue z p t + 1)%p=0) : p∣z^(2^t)+1 := by
  apply Nat.dvd_of_mod_eq_zero
  simpa only [correct,Nat.mod_add_mod] using h
end HighLayerWitnesses
/- The modular witness 2717908993 and its child 281 are from @Draconna, project PR #53038. The child 47 of 281 gives a second supplier of 3 without a support-arm assumption. -/
namespace Fixed257Collision24
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_2717908993 : Nat.Prime 2717908993 := by
  apply lucas_primality 2717908993 (5 : ZMod 2717908993) (FastLucasMod.eq_one (n := 2717908993) (g := 5) (j := 32) (by decide) (by decide +kernel))
  intro q hq hd
  rw [show 2717908993-1 = 2^25*(3^4) by decide] at hd
  rcases hq.dvd_mul.mp hd with hh | hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_2).mp (hq.dvd_of_dvd_pow hh)
    exact FastLucasMod.ne_one (n := 2717908993) (g := 5) (j := 32) (by decide) (by decide +kernel)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp (hq.dvd_of_dvd_pow hd)
  exact FastLucasMod.ne_one (n := 2717908993) (g := 5) (j := 32) (by decide) (by decide +kernel)
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num

theorem layer_excluded {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q : ℕ, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (exp : n.factorization 257=2^24*u) (odd : Odd u) : False := by
  have ⟨zp,z2,_⟩ := (rep 257).mpr rfl
  obtain ⟨zd,simple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' rep
  obtain ⟨pr,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨zp,zd,hn.2.ne'⟩) z2 simple
  have core (q : ℕ) (qp : q.Prime) (qd : q∣257^(n.factorization 257)) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq qp zp).mp (qp.dvd_of_dvd_pow qd))
  obtain ⟨closed,_,unique,_,_,_,root,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts pr core bal
  have seed : 2717908993∣(257:ℕ)^(2^24)+1 := HighLayerWitnesses.witness (by decide +kernel)
  have lift : (257:ℕ)^(2^24)+1∣1+257^(n.factorization 257) := by
    rw [exp,pow_mul,Nat.add_comm 1]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow ((257:ℕ)^(2^24)) 1
  have top := root 2717908993 prime_2717908993 (by decide) (by decide) (seed.trans lift)
  have left := closed 281 prime_281 (by decide) (by decide) 2717908993 top (by decide)
  have right := closed 47 prime_47 (by decide) (by decide) 281 left (by decide)
  have eq := unique 3 (by decide) (by decide) (by decide) 281 left 47 right (by decide) (by decide)
  exact (by decide : 281≠47) eq
#print axioms layer_excluded
end Fixed257Collision24
