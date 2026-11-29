import PrimeIndexEarlyForkReset
import BinaryFermatEightStep

namespace PrimeIndexEarlyForkReset
open Finset BinaryFermatEightStep

theorem eight_pure_impossible {m e t : ℕ} {P : Finset ℕ} {x : ℕ → ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^m+1)*(1+257^e)*(∏p∈P,(p+1))=2^(m+1)*257^e*(∏p∈P,p))
    (h5 : 5∈P) (ht : Odd t) (period : 132098∣t+1)
    (start : x 0=F (t+2)) (last : x 8∈P) :
    ¬∀i<8,Step (x i) (x (i+1)) := by
  intro steps
  have endpoint := fermat_eight ht start steps
  have dv : 257∣256^t+1 := by simpa using ht.nat_add_dvd_pow_add_pow 256 1
  have seed : 257*F t=256^t+1 := Nat.mul_div_cancel' dv
  exact reset_excluded hP bal h5 ht.pos seed period (endpoint ▸ last)

#print axioms eight_pure_impossible
end PrimeIndexEarlyForkReset
