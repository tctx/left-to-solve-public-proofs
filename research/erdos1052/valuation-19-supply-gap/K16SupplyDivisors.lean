import RepeatedBaseOrbitPhysical
import K16SupplyBandPhysical

namespace K17SupplyBand
open Finset BinaryFibreFactorization LargestChildForest RepeatedPhysicalWeight
open RepeatedSource257 MixedFibreLeafCensus

theorem original16 {a k u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (mandatory : H3Floor.core⊆P) (hk : 16≤k) (hu : Odd u) :
    ∃ f : ℕ → ℕ, Set.InjOn f (u.divisors : Set ℕ) ∧
      ∀ d∈u.divisors, f d∈P ∧ f d∣src (257^(2^k)) d ∧ 10^13 < supply P (f d) := by
  classical
  let b := (257:ℕ)^(2^k)
  have ht : 0<(2:ℕ)^k := by positivity
  have hu0 : u≠0 := by obtain ⟨t,ht⟩ := hu; omega
  have he := Nat.mul_pos ht (Nat.pos_of_ne_zero hu0)
  have hb : 1<b := Nat.one_lt_pow ht.ne' (by decide)
  have sf : Squarefree (b^u+1) := by
    simpa only [b,←pow_mul] using source_squarefree pr bal he
  obtain ⟨baseEq,baseLarge,baseOdd,baseZ,_⟩ := base_source ht hu
  have even : 2∣b+1 := ⟨_,baseEq.symm⟩
  have baseMem : 1∈u.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hu0⟩
  have divs (d : ℕ) (hd : d∈u.divisors) : src b d∣1+257^(2^k*u) := by
    rw [pow_mul,add_comm,product_fibres hb hu]
    exact (src_dvd hb even).trans (dvd_prod_of_mem (fibre b) hd)
  have cop : (u.divisors : Set ℕ).Pairwise (fun i j=>(src b i).Coprime (src b j)) := by
    intro i hi j hj ne
    exact ((coprime_fibres hb hu sf hi hj ne).of_dvd_left (src_dvd hb even)).of_dvd_right
      (src_dvd hb even)
  let T := fun d=>descendants P (src b d)
  have disj : (u.divisors : Set ℕ).PairwiseDisjoint T := by
    intro i hi j hj ne
    exact RepeatedSourceDisjoint.disjoint pr bal (divs i hi) (divs j hj) (cop hi hj ne)
  have cost (d : ℕ) (hd : d∈u.divisors) : ∃p∈factors (T d) (src b d),10^13 < supply (T d) p := by
    by_cases d1 : d=1
    · subst d
      have G := RepeatedDivisorForest.actual pr bal he seed (divs 1 hd)
        (by simpa [src,b] using baseOdd) (by simpa [src,b] using baseZ)
        (by simpa [src,b] using baseLarge)
      obtain ⟨p,hp,_,ub⟩ := RepeatedBaseOrbit.base_large (by omega : 8≤k) pr bal mandatory
        (fun q h=>(mem_filter.mp h).1 : T 1⊆P)
        (by simpa only [src,b,if_pos rfl,ite_true] using baseEq) G
      exact ⟨p,hp,ub⟩
    have low : 1<src b d := by simpa [src,d1] using one_lt_fibre hb (Nat.pos_of_mem_divisors hd)
    have notwo : ¬2∣src b d := by
      have co := coprime_fibres hb hu sf hd baseMem d1
      rw [fibre_one hb] at co
      intro h
      exact Nat.prime_two.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd (h.trans (src_dvd hb even)) even)
    have noz : ¬257∣src b d := by
      intro hz
      have dd := hz.trans (divs d hd)
      have pwr : 257∣257^(2^k*u) := dvd_pow_self _ he.ne'
      omega
    have G := RepeatedDivisorForest.actual pr bal he seed (divs d hd) notwo noz low
    have od := Odd.of_dvd_nat hu (Nat.dvd_of_mem_divisors hd)
    have hit := K17SupplyBand.large16 hk pr bal mandatory (fun q h=>(mem_filter.mp h).1 : T d⊆P) od
      (by simpa only [T,src,if_neg d1,b] using G)
    simpa only [src,if_neg d1,b] using hit
  choose! f hf large using cost
  refine ⟨f,?_,?_⟩
  · intro i hi j hj eq
    by_contra ne
    have a := (mem_filter.mp (hf i hi)).1
    have b' := (mem_filter.mp (hf j hj)).1
    exact (Finset.disjoint_left.mp (disj hi hj ne)) a (eq ▸ b')
  · intro d hd
    obtain ⟨mem,dv⟩ := mem_filter.mp (hf d hd)
    refine ⟨(mem_filter.mp mem).1,dv,(large d hd).trans_le ?_⟩
    have sub : children (T d) (f d) ⊆ children P (f d) := by
      intro q h
      obtain ⟨t,a⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp t).1,a⟩
    apply Nat.le_of_dvd (Finset.prod_pos (fun q h=>(pr q (mem_filter.mp h).1).1.pos))
    exact Finset.prod_dvd_prod_of_subset _ _ _ sub
#print axioms original16
end K17SupplyBand
