import Fixed257ActualDivisorCount
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum.Prime
namespace Fixed257OrderGaps
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem no_4096 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀ p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    {u : ℕ} (odd : Odd u) (eq : e=4096*u) : False := by
  have hz : Nat.Prime 257 := by norm_num
  have core (r : ℕ) (rp : r.Prime) (rd : r∣257^e) : r∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp hz).mp (rp.dvd_of_dvd_pow rd))
  obtain ⟨shift,_,own,_,_,_,root,_⟩ := OriginalSupply.facts (fun q h => ⟨(pr q h).1,(pr q h).2.1⟩) core bal
  have dv : 319489 ∣ 1+257^e := by
    rw [eq,pow_mul,Nat.add_comm 1]
    exact (by decide +kernel : 319489∣257^4096+1).trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow ((257:ℕ)^4096) 1)
  have h319489 := root 319489 (by norm_num) (by decide) (by decide) dv
  have h5 := shift 5 (by norm_num) (by decide) (by decide) 319489 h319489 (by decide)
  have h743 := shift 743 (by norm_num) (by decide) (by decide) 319489 h319489 (by decide)
  exact (by decide : (5:ℕ)≠743) (own 3 (by decide) (by decide) (by decide) 5 h5 743 h743 (by decide) (by decide))
#print axioms no_4096

theorem no_3072 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀ p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    {u : ℕ} (odd : Odd u) (eq : e=3072*u) : False := by
  have hz : Nat.Prime 257 := by norm_num
  have core (r : ℕ) (rp : r.Prime) (rd : r∣257^e) : r∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp hz).mp (rp.dvd_of_dvd_pow rd))
  obtain ⟨shift,_,own,_,_,_,root,_⟩ := OriginalSupply.facts (fun q h => ⟨(pr q h).1,(pr q h).2.1⟩) core bal
  have dv : 1130497 ∣ 1+257^e := by
    rw [eq,pow_mul,Nat.add_comm 1]
    exact (by decide +kernel : 1130497∣257^3072+1).trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow ((257:ℕ)^3072) 1)
  have h1130497 := root 1130497 (by norm_num) (by decide) (by decide) dv
  have h37 := shift 37 (by norm_num) (by decide) (by decide) 1130497 h1130497 (by decide)
  have h19 := shift 19 (by norm_num) (by decide) (by decide) 37 h37 (by decide)
  have h5 := shift 5 (by norm_num) (by decide) (by decide) 19 h19 (by decide)
  have h15277 := shift 15277 (by norm_num) (by decide) (by decide) 1130497 h1130497 (by decide)
  have h7639 := shift 7639 (by norm_num) (by decide) (by decide) 15277 h15277 (by decide)
  have h191 := shift 191 (by norm_num) (by decide) (by decide) 7639 h7639 (by decide)
  exact (by decide : (5:ℕ)≠191) (own 3 (by decide) (by decide) (by decide) 5 h5 191 h191 (by decide) (by decide))
#print axioms no_3072
end Fixed257OrderGaps
