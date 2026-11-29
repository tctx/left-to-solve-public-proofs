import ActualPrimePowerSourceLeaves

/-! Distinct layers in a single odd prime-power tower have disjoint ordinary
prime support in every candidate, by actual repeated-source squarefreeness. -/
namespace PrimePowerLayerCoprime
set_option maxRecDepth 6000
open Finset ElevenPrimePowerResidues RepeatedSource257
def level (k q t : ℕ) := (257^(2^k))^(q^t)+1

theorem level_dvd {k q i j : ℕ} (odd : Odd q) (le : i ≤ j) : level k q i∣level k q j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold level
  rw [pow_add q,pow_mul]
  simpa only [one_pow] using (show Odd (q^d) from odd.pow).nat_add_dvd_pow_add_pow ((257^(2^k))^(q^i)) 1

theorem layer_product {k q t : ℕ} (odd : Odd q) :
    fibre k q (t+1)*level k q t=level k q (t+1) := by
  change (level k q (t+1)/level k q t)*_=_
  exact Nat.div_mul_cancel (level_dvd odd (Nat.le_succ t))

theorem pair_divides {k q i j u : ℕ} (odd : Odd q) (hi : 0 < i) (ij : i < j)
    (hu : Odd u) (power : q^j∣u) :
    fibre k q i*fibre k q j∣1+257^(2^k*u) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  have hsmall : fibre k q (t+1) ∣ level k q (t+1) := ⟨_,(layer_product odd).symm⟩
  have hpre := hsmall.trans (level_dvd odd (by omega : t+1 ≤ s))
  have hpair := Nat.mul_dvd_mul_right hpre (fibre k q (s+1))
  rw [Nat.mul_comm (level k q s),layer_product odd] at hpair
  obtain ⟨w,rfl⟩ := power
  apply hpair.trans
  rw [pow_mul,pow_mul,Nat.add_comm 1]
  simpa only [level,one_pow] using (Nat.odd_mul.mp hu).2.nat_add_dvd_pow_add_pow ((257^(2^k))^(q^(s+1))) 1

theorem not_two {x : ℕ} (positive : 1 < x) (r : 2048∣x-1) : ¬2∣x := by omega
theorem not_257 {x : ℕ} (r : x%257=1) : ¬257∣x := by omega

theorem coprime {a k q i j u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (hk : 4 ≤ k) (pq : q.Prime) (odd : Odd q) (hi : 0 < i) (ij : i < j)
    (hu : Odd u) (power : q^j∣u) (branch : q%5=2 ∨ q%5=3 ∨ q%5=4) :
    Nat.Coprime (fibre k q i) (fibre k q j) := by
  obtain ⟨ci,ri,di⟩ := residues hk pq odd hi (by tauto)
  obtain ⟨cj,rj,dj⟩ := residues hk pq odd (by omega : 0 < j) (by tauto)
  have li : 1 < fibre k q i := by omega
  have lj : 1 < fibre k q j := by omega
  have d := pair_divides (k:=k) odd hi ij hu power
  apply Nat.coprime_of_squarefree_mul
  apply (ordinary_source pr bal d _ _ (by nlinarith)).1
  · exact fun h => (Nat.prime_two.dvd_mul.mp h).elim (not_two li di) (not_two lj dj)
  · exact fun h => ((show Nat.Prime 257 by norm_num).dvd_mul.mp h).elim (not_257 ri) (not_257 rj)

#print axioms coprime
end PrimePowerLayerCoprime
