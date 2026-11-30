import K18SupplyBandSound
import RepeatedRootSupplyCensus

namespace K18SupplyBand
open Finset BinaryFibreFactorization LargestChildForest RepeatedPhysicalWeight

theorem base_large {P T : Finset ℕ} {a e A c k : ℕ} (hk : 18≤k)
    (pr : ∀q∈P,q.Prime ∧ q≠2 ∧ q≠257)
    (bal : (2^a+1)*(1+257^e)*(∏q∈P,(q+1))=2^(a+1)*257^e*(∏q∈P,q))
    (mandatory : H3Floor.core⊆P) (sub : T⊆P) (seed : 2*A=257^(2^k)+1)
    (G : Forest T A c) : ∃p∈factors T A,(¬257∣p+1) ∧ 10^13<supply T p := by
  obtain ⟨p,hp,free,large⟩ := RepeatedRootSupplyCensus.base_free (by omega : 1≤k) seed G
  refine ⟨p,hp,free,?_⟩
  by_contra! small
  obtain ⟨mem,dv⟩ := mem_filter.mp hp
  have inc : p∣257^(2^k*1)+1 := by rw [mul_one,←seed]; exact dvd_mul_of_dvd_right dv 2
  obtain ⟨pp,p2,_⟩ := G.ordinary p mem
  have root := (RepeatedNonleafRoots.root_size pp p2 inc).2
  have mod4 : p%4=1 := root.of_dvd (show 4∣2^(k+1) from pow_dvd_pow 2 (by omega : 2≤k+1))
  have lo : 1≤(p+1).factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp (by omega : 2∣p+1)
  have high : ¬2≤(p+1).factorization 2 := mt
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p) (k:=2)).mpr
    (by change ¬4∣p+1; omega)
  have zero : (p+1).factorization 257=0 := Nat.factorization_eq_zero_of_not_dvd free
  have shape : p+1=2*257^0*supply T p := by
    simpa only [supply,show (p+1).factorization 2=1 by omega,pow_one,zero] using G.shift_product p mem
  have res := (RepeatedRootSupplyGap.dyadic root shape).of_dvd (show M∣2^k from pow_dvd_pow 2 hk)
  simp only [pow_zero,one_mul] at res
  have mem := small_mem pr bal mandatory sub small (res.of_dvd (by decide : 256∣M))
  have eq := one_of_class mem res
  have pos : 0<(2:ℕ)^k := by positivity
  omega
#print axioms base_large
end K18SupplyBand
