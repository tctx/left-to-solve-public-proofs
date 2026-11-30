import RepeatedRootSupplyGap
import RepeatedDivisorCostBundle

/-! Every true divisor label of a repeated source forces a disjoint large child product. -/
namespace RepeatedRootSupplyCensus
open Finset BinaryFibreFactorization LargestChildForest RepeatedPhysicalWeight
open RepeatedSource257 MixedFibreLeafCensus

theorem base_free {k e A : ℕ} {T : Finset ℕ} (hk : 1≤k) (seed : 2*A=257^(2^k)+1)
    (G : Forest T A e) : ∃p∈factors T A,(¬257∣p+1) ∧ 2^k < supply T p := by
  classical
  by_contra! small
  have residue (p : ℕ) (hp:p∈factors T A) : (p:ZMod 257)= -1 := by
    obtain ⟨mem,dv⟩ := mem_filter.mp hp
    have inc : p∣257^(2^k*1)+1 := by rw [mul_one,←seed]; exact dvd_mul_of_dvd_right dv 2
    obtain ⟨pp,p2,_⟩ := G.ordinary p mem
    obtain ⟨big,root⟩ := RepeatedNonleafRoots.root_size pp p2 inc
    have mod4 : p%4=1 := root.of_dvd (show 4∣2^(k+1) from pow_dvd_pow 2 (by omega : 2≤k+1))
    have lo : 1≤(p+1).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp (by omega : 2∣p+1)
    have no : ¬(2:ℕ)^2∣p+1 := by change ¬4∣p+1; omega
    have high : ¬2≤(p+1).factorization 2 := mt
      (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p) (k:=2)).mpr no
    have shape : p+1=2*257^(charge p)*supply T p := by
      simpa only [charge,supply,show (p+1).factorization 2=1 by omega,pow_one] using G.shift_product p mem
    have pos : charge p≠0 := by
      intro zero
      rw [zero,pow_zero,mul_one] at shape
      have free : ¬257∣p+1 := by
        intro dvd
        have lo := ((show Nat.Prime 257 by norm_num).dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp dvd
        change 1≤charge p at lo
        omega
      have sm := small p hp free
      rw [pow_succ] at big
      omega
    have dvd : 257∣p+1 := by
      rw [shape]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ pos) _) _
    have eq := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
    push_cast at eq
    linear_combination eq
  have prod := congrArg (Nat.castRingHom (ZMod 257)) G.root_product
  change (A:ZMod 257)=↑(∏p∈factors T A,p : ℕ) at prod
  rw [Nat.cast_prod,Finset.prod_congr rfl residue,Finset.prod_const] at prod
  have squared : (A:ZMod 257)^2=1 := by
    rw [prod,←pow_mul,Nat.mul_comm,pow_mul]
    simp
  have two := congrArg (Nat.castRingHom (ZMod 257)) seed
  change (↑(2*A:ℕ):ZMod 257)=↑(257^(2^k)+1:ℕ) at two
  push_cast at two
  rw [show (257:ZMod 257)=0 by decide,zero_pow (by positivity : (2:ℕ)^k≠0),zero_add] at two
  have bad : (3:ZMod 257)=0 := by linear_combination (2*(A:ZMod 257)+1)*two-4*squared
  exact (by decide : (3:ZMod 257)≠0) bad
#print axioms base_free

theorem base {k e A : ℕ} {T : Finset ℕ} (hk : 1≤k) (seed : 2*A=257^(2^k)+1)
    (G : Forest T A e) : ∃p∈factors T A,2^k < supply T p := by
  obtain ⟨p,hp,_,h⟩ := base_free hk seed G
  exact ⟨p,hp,h⟩

theorem original {a k u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 1≤k) (hu : Odd u) :
    ∃ f : ℕ → ℕ, Set.InjOn f (u.divisors : Set ℕ) ∧
      ∀ d∈u.divisors, f d∈P ∧ f d∣src (257^(2^k)) d ∧ 2^k < supply P (f d) := by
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
  have cost (d : ℕ) (hd : d∈u.divisors) : ∃p∈factors (T d) (src b d),2^k < supply (T d) p := by
    by_cases d1 : d=1
    · subst d
      have G := RepeatedDivisorForest.actual pr bal he seed (divs 1 hd)
        (by simpa [src,b] using baseOdd) (by simpa [src,b] using baseZ)
        (by simpa [src,b] using baseLarge)
      exact base (k:=k) hk (by simpa only [src,b,if_pos rfl,ite_true] using baseEq) G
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
    have hit := RepeatedRootSupplyGap.exists_large hk od (T:=T d)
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
#print axioms original
end RepeatedRootSupplyCensus
