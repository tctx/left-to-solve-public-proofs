import GreedySourceOrder
import OrdinaryResidueLabels

/-! The actual fixed-257 binary root congruence combines the algebraic
order with the public ordinary-seed residue and label-three exclusions.
The combination was highlighted by an Atlas subscription review. -/
namespace GreedySourceOrder
open Finset

theorem actual_root_congruence {m e l r : ℕ} {P : Finset ℕ} (hm : Odd m)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (seed : (2^(8*m)+1).factorization 257=1) (hl : l.Prime) (dl : l∣m)
    (rp : r.Prime) (r2 : r≠2) (r257 : r≠257) (dr : r∣256^l+1) : 96*l∣r-1 := by
  have binary := root_congruence hl rp r2 r257 dr
  obtain ⟨k,eq⟩ := dl
  have ok := (Nat.odd_mul.mp (eq ▸ hm)).2
  have lift : 256^l+1∣256^m+1 := by
    rw [eq,pow_mul]
    simpa using ok.nat_add_dvd_pow_add_pow ((256:ℕ)^l) 1
  have not2 : r%3≠2 := fun h => Fixed257RootResidues.ordinary_seed_residue hm hP bal seed rp r257 h (dr.trans lift)
  have not0 : r%3≠0 := by
    intro z
    have eq3 := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) rp).mp (Nat.dvd_of_mod_eq_zero z)
    have bound := Nat.le_of_dvd (by have := rp.two_le; omega : 0<r-1) binary
    have := hl.two_le
    omega
  have rem : r%3=1 := by omega
  have three : 3∣r-1 := ⟨r/3,by omega⟩
  have rel : Nat.Coprime 3 l := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr
    (fun bad => Fixed257ActualDivisorCount.no_three hm hP bal (bad.trans ⟨k,eq⟩))
  have co : Nat.Coprime 3 (32*l) := (by decide : Nat.Coprime 3 32).mul_right rel
  have combined := co.mul_dvd_of_dvd_of_dvd three binary
  simpa only [←Nat.mul_assoc] using combined

#print axioms actual_root_congruence
end GreedySourceOrder
