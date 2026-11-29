import OrdinaryResidueLabels

/-! Obstructions from the first shift of a prime cyclotomic quotient
in the fixed-257 inventory of Erdős 1052. -/
namespace PrimeQuotientShiftObstructions
open Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

theorem shifted_dvd {l F q d r : ℕ} (seed : 257*F=256^l+1)
    (cop : Nat.Coprime q 257)
    (cycle : 256^d ≡ 1 [MOD q]) (hit : q∣256^r+258)
    (res : l%d=r) : q∣F+1 := by
  have c := cycle.pow (l/d)
  simp only [one_pow] at c
  have a : 256^l ≡ 256^r [MOD q] := by
    calc
      256^l = 256^(l%d)*(256^d)^(l/d) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
      _ ≡ 256^r*1 [MOD q] := res ▸ c.mul_left _
      _ = _ := mul_one _
  have equal : 257*(F+1)=256^l+258 := by omega
  exact cop.dvd_of_dvd_mul_left (equal ▸ ((a.add_right 258).dvd_iff (dvd_refl q)).mpr hit)

theorem exclusions {m e x : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^m+1)*(1+257^e)*(∏p∈P,(p+1))=2^(m+1)*257^e*(∏p∈P,p))
    (h5 : 5∈P) (hx : x∈P) {q : ℕ} (qp : q.Prime) (q2 : q≠2) (q5 : q≠5)
    (q257 : q≠257) (neg : q%3=2) : ¬q∣x+1 := by
  have core (r : ℕ) (rp : r.Prime) (rd : r∣257^e) : r∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp (by norm_num : Nat.Prime 257)).mp (rp.dvd_of_dvd_pow rd))
  obtain ⟨closed,_,unique,_,_,_,_,_⟩ := OriginalSupply.facts
    (fun p h => ⟨(hP p h).1,(hP p h).2.1⟩) core bal
  intro dv
  have mem := closed q qp q2 (by simpa using q257) x hx dv
  exact q5 (unique 3 (by decide) (by decide) (by decide) q mem 5 h5 (by omega) (by decide))

theorem no_prime_root_at_residues {m e l F : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^m+1)*(1+257^e)*(∏p∈P,(p+1))=2^(m+1)*257^e*(∏p∈P,p))
    (h5 : 5∈P) (seed : 257*F=256^l+1)
    (res : l%11=9 ∨ l%65=49 ∨ l%17=9 ∨ l%119=19 ∨ l%7735=1571) : F∉P := by
  intro hF
  have rule := @exclusions m e F P hP bal h5 hF
  rcases res with h|h|h|h|h
  · exact rule (q:=23) (by decide) (by decide) (by decide) (by decide) (by decide)
      (shifted_dvd seed (by decide) (by decide) (by decide) h)
  · exact rule (q:=131) (by decide) (by decide) (by decide) (by decide) (by decide)
      (shifted_dvd seed (by decide) (by decide) (by decide) h)
  · exact rule (q:=137) (by decide) (by decide) (by decide) (by decide) (by decide)
      (shifted_dvd seed (by decide) (by decide) (by decide) h)
  · exact rule (q:=239) (by decide) (by decide) (by decide) (by decide) (by decide)
      (shifted_dvd seed (by decide) (by decide) (by decide) h)
  · exact rule (q:=30941) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (shifted_dvd seed (by decide) (by decide +kernel) (by decide +kernel) h)

#print axioms no_prime_root_at_residues
end PrimeQuotientShiftObstructions
