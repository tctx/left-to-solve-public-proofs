import PrimePowerSourceLeaves
import RepeatedDivisorForest

namespace ActualPrimePowerSourceLeaves
open Finset LargestChildForest ElevenPrimePowerResidues RepeatedSource257

theorem source_divides {k q j u : ℕ} (odd : Odd q) (hj : 0<j)
    (hu : Odd u) (power : q^j∣u) : fibre k q j ∣ 1+257^(2^k*u) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨w,rfl⟩ := power
  have hw : Odd w := (Nat.odd_mul.mp hu).2
  let X : ℕ := 257^(2^k)
  have den : X^(q^t)+1 ∣ X^(q^(t+1))+1 := by
    rw [pow_succ q t,pow_mul]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (X^(q^t)) 1
  have numerator : fibre k q (t+1) ∣ X^(q^(t+1))+1 := by
    change (X^(q^(t+1))+1)/(X^(q^t)+1) ∣ _
    exact ⟨_,(Nat.div_mul_cancel den).symm⟩
  apply numerator.trans
  rw [pow_mul,pow_mul,Nat.add_comm 1]
  simpa only [X,one_pow] using hw.nat_add_dvd_pow_add_pow (X^(q^(t+1))) 1

theorem actual_two_leaves {a k q j u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 4≤k) (pq : q.Prime) (odd : Odd q)
    (hj : 0<j) (hu : Odd u) (power : q^j∣u)
    (branch : q%5=2 ∨ q%5=3 ∨ q%5=4 ∨ (q=5 ∧ j=1)) :
    let T := descendants P (fibre k q j)
    2≤(T.filter (fun p=>children T p=∅)).card := by
  obtain ⟨cut,res,dy⟩ := residues hk pq odd hj branch
  have hu' : 0<u := by obtain ⟨x,hx⟩ := hu; omega
  have he := Nat.mul_pos (pow_pos (by decide : 0<2) k) hu'
  have G := RepeatedDivisorForest.actual pr bal he seed (source_divides odd hj hu power)
    (by omega) (by omega) (by omega)
  exact PrimePowerSourceLeaves.two_leaves G hk pq odd hj branch

#print axioms actual_two_leaves
end ActualPrimePowerSourceLeaves
