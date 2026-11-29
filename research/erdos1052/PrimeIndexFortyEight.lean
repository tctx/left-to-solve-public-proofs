import PrimeIndexFirstBranch
import PrimeQuotientShiftObstructions

/-! Atlas suggested the forbidden grandchild 769; its exact period here
is 48. The contradiction uses the unique supplier of 3. -/
namespace PrimeIndexFortyEight
open Finset LargestChildForest

theorem source_mark_or_fork {P : Finset ℕ} {m e l f : ℕ} (G : Forest P f e)
    (bal : (2^m+1)*(1+257^e)*(∏p∈P,(p+1))=2^(m+1)*257^e*(∏p∈P,p))
    (h5 : 5∈P) (root : f∈P) (big : 3<f) (hl : 0<l)
    (seed : 257*f=256^l+1) (res : l%48=47) :
    257∣f+1 ∨ ∃r∈P,∃s∈P,r∣f+1 ∧ s∣f+1 ∧ r<s := by
  by_cases mark : 257∣f+1
  · exact Or.inl mark
  right
  have c := (show 256^48≡1 [MOD 769] by decide +kernel).pow (l/48)
  have residue : 256^l≡766 [MOD 769] := by
    calc
      256^l=256^(l%48)*(256^48)^(l/48) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
      _ ≡ 256^47*1 [MOD 769] := by rw [res]; simpa only [one_pow,mul_one] using c.mul_left ((256:ℕ)^47)
      _ ≡ 766 [MOD 769] := by decide +kernel
  have fre : f%769=766 :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 769 257=1)
      (show 257*f≡257*766 [MOD 769] by rw [seed]; exact (residue.add_right 1).trans (by decide))
  have df : 4∣256^l := (show 4∣256 by decide).trans (dvd_pow_self _ hl.ne')
  have f4 : f%4=1 := by clear * - seed df; omega
  let x := (f+1)/2
  have dx : 769∣x+1 := by dsimp [x]; clear * - f4 fre; omega
  have NX : x∉P := by
    intro hx
    have core (r : ℕ) (rp : r.Prime) (rd : r∣257^e) : r∈({257}:Finset ℕ) :=
      mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp (by norm_num : Nat.Prime 257)).mp (rp.dvd_of_dvd_pow rd))
    obtain ⟨closed,_,_,_,_,_,_,_⟩ := OriginalSupply.facts
      (fun p h => ⟨(G.ordinary p h).1,(G.ordinary p h).2.1⟩) core bal
    have h769 := closed 769 (by norm_num) (by decide) (by decide) x hx dx
    exact PrimeQuotientShiftObstructions.exclusions G.ordinary bal h5 h769
      (q:=11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply PrimeIndexFirstBranch.pair_at_exit (b:=1) G root NX
  · dsimp [x]; omega
  · exact Nat.odd_iff.mpr (by dsimp [x]; clear * - f4; omega)
  · dsimp [x]; clear * - f4; omega
  · exact mark

#print axioms source_mark_or_fork
end PrimeIndexFortyEight
