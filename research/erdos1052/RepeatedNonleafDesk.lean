import RepeatedNonleafRoots
import K19CoreLeafBudget
import MovingPrimePositions

/-! Every large repeated-source fibre below has its own ordinary nonleaf
root outside the mandatory support. Its unit of dyadic valuation is
separate from each terminal leaf and from the mandatory support reserve. -/
namespace RepeatedNonleafDesk
open Finset LargestChildForest BinaryFibreFactorization MixedFibreLeafCensus RepeatedSource257
open JointOuterInventory K19CoreLeafBudget
open private RepeatedNonleafRoots.prime_power_large from RepeatedNonleafRoots

private theorem select_roots {a k u : ℕ} {P D : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 1≤k) (hu : Odd u) (sub : D⊆u.divisors)
    (large : ∀d∈D,2^(2*(2^k*d))-1<src (257^(2^k)) d) :
    ∃R : Finset ℕ,R.card=D.card ∧ ∀r∈R,r∈P ∧ 2^(k+1)<r ∧ (children P r).Nonempty := by
  classical
  let b := (257:ℕ)^(2^k)
  have ht : 0<(2:ℕ)^k := by positivity
  have uz : u≠0 := by obtain ⟨v,h⟩:=hu; omega
  have he := Nat.mul_pos ht (Nat.pos_of_ne_zero uz)
  have hb : 1<b := Nat.one_lt_pow ht.ne' (by decide)
  have sf : Squarefree (b^u+1) := by simpa only [b,←pow_mul] using source_squarefree pr bal he
  obtain ⟨baseEq,_,baseOdd,_,_⟩ := base_source ht hu
  have even : 2∣b+1 := ⟨_,baseEq.symm⟩
  have baseMem : 1∈u.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,uz⟩
  have globalDiv (d : ℕ) (h : d∈u.divisors) : src b d∣b^u+1 := by
    rw [product_fibres hb hu]
    exact (src_dvd hb even).trans (dvd_prod_of_mem (fibre b) h)
  have cop : (u.divisors : Set ℕ).Pairwise (fun i j=>(src b i).Coprime (src b j)) := by
    intro i hi j hj ne
    exact ((coprime_fibres hb hu sf hi hj ne).of_dvd_left (src_dvd hb even)).of_dvd_right (src_dvd hb even)
  have hpowers : ∀w:ℕ,w.Prime → w∣257^(2^k*u) → w∈({257}:Finset ℕ) := fun w wp dv=>
      mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq wp (by norm_num : Nat.Prime 257)).mp (wp.dvd_of_dvd_pow dv))
  obtain ⟨_,_,_,_,_,_,root,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
      (fun r hr=>⟨(pr r hr).1,(pr r hr).2.1⟩) hpowers bal
  have glob := forest_of_balance (F:=1) pr bal he seed (one_dvd _) (by decide) (by decide)
  have get (d : ℕ) (hd : d∈D) : ∃r∈(src b d).primeFactors,r∈P ∧ 2^(k+1)<r ∧ (children P r).Nonempty := by
    have mem := sub hd
    have pos := Nat.pos_of_mem_divisors mem
    have od := Odd.of_dvd_nat hu (Nat.dvd_of_mem_divisors mem)
    have gdiv := globalDiv d mem
    have ldiv : src b d∣257^(2^k*d)+1 := by
      rw [pow_mul]
      change src b d∣b^d+1
      rw [product_fibres hb od]
      exact (src_dvd hb even).trans (dvd_prod_of_mem (fibre b) (Nat.mem_divisors.mpr ⟨dvd_rfl,pos.ne'⟩))
    have notwo : ¬2∣src b d := by
      by_cases d1 : d=1
      · subst d;simpa only [src,if_pos rfl,ite_true,b] using baseOdd
      · have co := coprime_fibres hb hu sf mem baseMem d1
        rw [fibre_one hb] at co
        intro h
        exact Nat.prime_two.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd (h.trans (src_dvd hb even)) even)
    apply RepeatedNonleafRoots.nonleaf glob hk pos (sf.squarefree_of_dvd gdiv) ldiv _ (large d hd)
    intro r hr
    obtain ⟨rp,rv,_⟩ := Nat.mem_primeFactors.mp hr
    have sup : r∣1+257^(2^k*u) := by rw [pow_mul,Nat.add_comm];exact rv.trans gdiv
    have r2 : r≠2 := fun h=>notwo (h ▸ rv)
    have rz : r≠257 := by
      intro eq
      have dz := dvd_pow_self 257 he.ne'
      rw [eq] at sup
      omega
    exact root r rp r2 (by simpa using rz) sup
  let f (d : ℕ) := if h : d∈D then Classical.choose (get d h) else 0
  have chosen (d : ℕ) (h : d∈D) : f d∈(src b d).primeFactors ∧ f d∈P ∧
      2^(k+1)<f d ∧ (children P (f d)).Nonempty := by simpa only [f,dif_pos h] using Classical.choose_spec (get d h)
  refine ⟨D.image f,card_image_iff.mpr ?_,?_⟩
  · intro d hd t ht same
    by_contra ne
    have prime := (Nat.mem_primeFactors.mp (chosen d hd).1).1
    have left := Nat.dvd_of_mem_primeFactors (chosen d hd).1
    have right := Nat.dvd_of_mem_primeFactors (chosen t ht).1
    rw [←same] at right
    exact prime.not_dvd_one ((cop (sub hd) (sub ht) ne).gcd_eq_one ▸ Nat.dvd_gcd left right)
  · intro r hr
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hr
    exact (chosen d hd).2

private theorem reserve_nonleaf {a e : ℕ} {P C R : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (ha : 0<a) (sub : C⊆P) (sel : ∀r∈R,r∈P ∧ r∉C ∧ (children P r).Nonempty)
    {v : ℕ} (fee : (leaves C).card+v≤∑p∈C,weight p) :
    (leaves P).card+R.card+v≤a := by
  classical
  have total := SharpBinaryAllocationWide.dyadic_budget pr bal ha
  change ∑p∈P,weight p=a at total
  have splice := sum_sdiff sub (f:=weight)
  have unit : (P\C).card≤∑p∈P\C,weight p := by
    calc
      _=∑p∈P\C,(1:ℕ) := by simp
      _≤_ := by
        apply sum_le_sum
        intro p hp
        have facts := pr p (mem_sdiff.mp hp).1
        obtain ⟨k,hk⟩ := facts.1.odd_of_ne_two facts.2.1
        exact (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp ⟨k+1,by omega⟩
  have apart : Disjoint (leaves P) R := disjoint_left.mpr (by
    intro r leaf root
    have empty := (mem_filter.mp leaf).2
    exact (sel r root).2.2.ne_empty empty)
  have inc : leaves P∪R⊆(P\C)∪leaves C := by
    intro p h
    rcases mem_union.mp h with leaf|r
    · obtain ⟨pp,zero⟩ := mem_filter.mp leaf
      by_cases h : p∈C
      · refine mem_union_right _ (mem_filter.mpr ⟨h,eq_empty_iff_forall_notMem.mpr ?_⟩)
        intro q m
        have inP : q∈children P p := mem_filter.mpr ⟨sub (mem_filter.mp m).1,(mem_filter.mp m).2⟩
        simp [zero] at inP
      · exact mem_union_left _ (mem_sdiff.mpr ⟨pp,h⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨(sel p r).1,(sel p r).2.1⟩)
  have count := (card_le_card inc).trans (card_union_le _ _)
  rw [card_union_of_disjoint apart] at count
  omega

private theorem core_max (c : Branch) : ∀p∈mandatoryCore c,p≤4111 := by
  cases c <;> simp [mandatoryCore]

theorem cost {a k u : ℕ} {P D : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 19≤k) (hu : Odd u) (ha : 0<a)
    (c : Branch) (mandatory : mandatoryCore c⊆P) (sub : D⊆u.divisors)
    (large : ∀d∈D,2^(2*(2^k*d))-1<src (257^(2^k)) d) :
    (leaves P).card+D.card+reserve c≤a := by
  obtain ⟨R,card,all⟩ := select_roots pr bal seed (by omega) hu sub large
  have lo : (2:ℕ)^13≤2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [←card]
  apply reserve_nonleaf pr bal ha mandatory _ (core_cost c)
  intro r hr
  obtain ⟨mem,big,rest⟩ := all r hr
  exact ⟨mem,fun h=>(by have := core_max c r h; omega),rest⟩

private def powers (u q : ℕ) : Finset ℕ := (range (u.factorization q)).image (fun i=>q^(i+1))

private theorem power_data {u k : ℕ} (hu : Odd u) :
    ∃D : Finset ℕ,D⊆u.divisors ∧ D.card=1+(∑q∈u.primeFactors,u.factorization q) ∧
      ∀d∈D,2^(2*(2^k*d))-1<src (257^(2^k)) d := by
  classical
  have uz : u≠0 := by obtain ⟨v,h⟩:=hu;omega
  let A := u.primeFactors.biUnion (powers u)
  have prime {q : ℕ} (hq : q∈u.primeFactors) := (Nat.mem_primeFactors.mp hq).1
  have form {d} (hd : d∈A) : ∃q∈u.primeFactors,∃i<u.factorization q,q^(i+1)=d := by
    obtain ⟨q,hq,inside⟩ := mem_biUnion.mp hd
    obtain ⟨i,hi,eq⟩ := mem_image.mp inside
    exact ⟨q,hq,i,mem_range.mp hi,eq⟩
  have covered : A⊆u.divisors := by
    intro d hd
    obtain ⟨q,hq,i,hi,rfl⟩ := form hd
    exact Nat.mem_divisors.mpr ⟨((prime hq).pow_dvd_iff_le_factorization uz).mpr hi,uz⟩
  have nonbase : 1∉A := by
    intro h
    obtain ⟨q,hq,i,_,eq⟩ := form h
    have gt := Nat.one_lt_pow (by omega : i+1≠0) (prime hq).one_lt
    omega
  have blocks : (u.primeFactors:Set ℕ).PairwiseDisjoint (powers u) := by
    intro q hq r hr ne
    apply disjoint_left.mpr
    intro d h1 h2
    obtain ⟨i,_,di⟩ := mem_image.mp h1
    obtain ⟨j,_,dj⟩ := mem_image.mp h2
    have div : q∣r^(j+1) := by rw [dj,←di];exact dvd_pow_self _ (by omega)
    exact ne ((Nat.prime_dvd_prime_iff_eq (prime hq) (prime hr)).mp ((prime hq).dvd_of_dvd_pow div))
  have count : A.card=∑q∈u.primeFactors,u.factorization q := by
    rw [show A=u.primeFactors.biUnion (powers u) from rfl,card_biUnion blocks]
    apply sum_congr rfl
    intro q hq
    have inj : Function.Injective (fun i : ℕ=>q^(i+1)) := by
      intro i j eq
      have h := Nat.pow_right_injective (prime hq).two_le eq
      omega
    simp only [powers,card_image_of_injective _ inj,card_range]
  refine ⟨insert 1 A,insert_subset (Nat.mem_divisors.mpr ⟨one_dvd _,uz⟩) covered,?_,?_⟩
  · rw [card_insert_of_notMem nonbase,count,Nat.add_comm]
  · intro d hd
    rcases mem_insert.mp hd with rfl|inA
    · simpa only [src,if_pos rfl,ite_true] using RepeatedNonleafRoots.base_large k
    · obtain ⟨q,hq,i,_,rfl⟩ := form inA
      have qp := prime hq
      have odd := Odd.of_dvd_nat hu (Nat.dvd_of_mem_primeFactors hq)
      have qbig : 2<q := by obtain ⟨t,h⟩:=odd; have :=qp.two_le;omega
      have gt := Nat.one_lt_pow (by omega : i+1≠0) qp.one_lt
      simpa only [src,if_neg (show q^(i+1)≠1 by omega)] using RepeatedNonleafRoots.prime_power_large (k:=k) (h:=i) qp qbig

theorem budget {a k u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 19≤k) (hu : Odd u) (ha : 0<a)
    (c : Branch) (mandatory : mandatoryCore c⊆P) :
    u.divisors.card+1+(∑q∈MovingPrimePositions.chargedPrimes k u,u.factorization q)+
      (1+∑q∈u.primeFactors,u.factorization q)+reserve c≤a := by
  obtain ⟨D,sub,card,large⟩ := power_data (k:=k) hu
  have roots := cost pr bal seed hk hu ha c mandatory sub large
  have leaf := MovingPrimePositions.budget pr bal seed hk hu
  change _≤(leaves P).card at leaf
  rw [card] at roots
  omega

theorem slices1928 {k u q m : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^1928+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(1928+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : ((2:ℕ)^1928+1).factorization 257=1) (hk : 19≤k) (hu : Odd u)
    (mandatory : mandatoryCore .split3967⊆P) (qp : q.Prime) (div : q∣u) (power : q^m∣u) :
    m≤949 ∧ (MovingPrimePositions.charged k q → m≤632) := by
  classical
  have main := budget pr bal seed hk hu (by decide) .split3967 mandatory
  have uz : u≠0 := by obtain ⟨v,h⟩:=hu;omega
  have qmem := Nat.mem_primeFactors.mpr ⟨qp,div,uz⟩
  have mult := (qp.pow_dvd_iff_le_factorization uz).mp power
  have each : u.factorization q≤∑t∈u.primeFactors,u.factorization t := single_le_sum (fun _ _=>Nat.zero_le _) qmem
  obtain ⟨D,sub,card,_⟩ := power_data (k:=k) hu
  have count := card_le_card sub
  rw [card] at count
  change _+27≤1928 at main
  constructor
  · omega
  · intro charged
    have mem : q∈MovingPrimePositions.chargedPrimes k u := mem_filter.mpr ⟨qmem,charged⟩
    have extra : u.factorization q≤∑t∈MovingPrimePositions.chargedPrimes k u,u.factorization t :=
      single_le_sum (fun _ _=>Nat.zero_le _) mem
    omega

#print axioms budget
#print axioms slices1928
end RepeatedNonleafDesk
