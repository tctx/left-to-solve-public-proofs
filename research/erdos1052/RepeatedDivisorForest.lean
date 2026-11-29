import LargestChildForest
import RepeatedBaseJoint
import Mathlib.Data.Nat.Squarefree

/-! Restrict the original unitary balance to the actual descendants of any
odd divisor of the repeated source. The local charge parameter is explicit. -/
namespace RepeatedDivisorForest
open Finset LargestChildForest RepeatedSource257
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)

theorem actual {a e F : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (he : 0<e) (seed : (2^a+1).factorization 257=1)
    (divide : F∣1+257^e) (odd : ¬2∣F) (nz : ¬257∣F) (large : 1<F) :
    let T := descendants P F
    Forest T F (1+∑p∈T,(p+1).factorization 257) := by
  classical
  let T := descendants P F
  have sub : T⊆P := filter_subset _ _
  have glob := forest_of_balance (F:=1) pr bal he seed (one_dvd _) (by decide) (by decide)
  have hk : ∀w:ℕ,w.Prime → w∣257^e → w∈({257}:Finset ℕ) :=
    fun w hw hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hw (by norm_num)).mp (hw.dvd_of_dvd_pow hd))
  obtain ⟨_,_,_,_,_,_,root,free⟩ := facts (fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩) hk bal
  have hsq := (ordinary_source pr bal divide odd nz large).1
  have fs : factors T F=F.primeFactors := by
    ext r
    constructor
    · intro h
      obtain ⟨rt,rd⟩ := mem_filter.mp h
      exact Nat.mem_primeFactors.mpr ⟨(pr r (sub rt)).1,rd,by omega⟩
    · intro h
      obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp h
      have r2 : r≠2 := fun eq => odd (eq ▸ rd)
      have rz : r≠257 := fun eq => nz (eq ▸ rd)
      have rP := root r rp r2 (by simpa using rz) (rd.trans divide)
      have rT : r∈T := mem_filter.mpr ⟨rP,r,rP,rd,Relation.ReflTransGen.refl⟩
      exact mem_filter.mpr ⟨rT,rd⟩
  refine ⟨fun p hp=>pr p (sub hp),fs ▸ (Nat.prod_primeFactors_of_squarefree hsq).symm,?_,?_,?_,rfl⟩
  · intro p hp
    have eq : children T p=children P p := by
      ext q
      constructor
      · intro h
        obtain ⟨hq,hd⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨sub hq,hd⟩
      · intro h
        obtain ⟨hq,hd⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨(edge_iff pr bal divide (sub hp) hq hd).mp hp,hd⟩
    rw [eq]
    exact glob.shift_product p (sub hp)
  · intro r hr p hp q hq
    exact glob.owner r (sub hr) p (sub hp) q (sub hq)
  · intro r hr p hp
    obtain ⟨rt,rd⟩ := mem_filter.mp hr
    obtain ⟨rp,r2,rz⟩ := pr r (sub rt)
    exact free r rp r2 (by simpa using rz) (rd.trans divide) p (sub hp)

#print axioms actual
end RepeatedDivisorForest
