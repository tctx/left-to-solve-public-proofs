import RepeatedNonleafDesk
import DivisorFibreLeafCensus
import RepeatedBaseJoint
import JointIndexFilter
import RepeatedUniformEnvelope
import SharpBinaryAllocationWide

/-! Every divisor fibre uses at least two vertices. A prime nonbase fibre
cannot itself be terminal by its residue modulo 257. A composite fibre
has at least two roots and hence at least two leaves. The quantitative
nonleaf proof supplies another unit for the charged prime-power fibres. -/
namespace RepeatedAbsoluteCensus
open Finset LargestChildForest BinaryFibreFactorization MixedFibreLeafCensus RepeatedSource257
open JointOuterInventory K19CoreLeafBudget MovingPrimePositions
open private RepeatedNonleafDesk.reserve_nonleaf RepeatedNonleafDesk.core_max from RepeatedNonleafDesk
open private RepeatedNonleafRoots.prime_power_large from RepeatedNonleafRoots
open private MixedFibreLeafCensus.powers from LocalDivisorFibreCensus

private theorem terminal_form {P : Finset ℕ} {B E p k d : ℕ} (G : Forest P B E) (hk : 1≤k)
    (mem : p∈P) (leaf : children P p=∅) (src : p∣257^(2^k*d)+1) :
    p+1=2*257^((p+1).factorization 257) := by
  obtain ⟨pp,p2,_⟩ := G.ordinary p mem
  have r := (RepeatedNonleafRoots.root_size pp p2 src).2.of_dvd
    (show 4∣2^(k+1) from pow_dvd_pow 2 (by omega : 2≤k+1))
  have mod4 : p%4=1 := r
  have val : (p+1).factorization 2=1 := by
    have lo : 1≤(p+1).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp (by omega : 2∣p+1)
    have no : ¬(2:ℕ)^2∣p+1 := by change ¬4∣p+1;omega
    have high : ¬2≤(p+1).factorization 2 := mt
      (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p) (k:=2)).mpr no
    omega
  simpa only [leaf,prod_empty,mul_one,val,pow_one] using G.shift_product p mem

private theorem select_roots {a k u : ℕ} {P D : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 19≤k) (hu : Odd u) (sub : D⊆u.divisors)
    (large : ∀d∈D,2^(2*(2^k*d))-1<src (257^(2^k)) d ∨ (src (257^(2^k)) d).Prime) :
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
    have members : ∀r∈(src b d).primeFactors,r∈P := by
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
    rcases large d hd with hi|single
    · exact RepeatedNonleafRoots.nonleaf glob (by omega) pos (sf.squarefree_of_dvd gdiv) ldiv members hi
    let p := src b d
    have pp : p.Prime := single
    have rootPrime : p∈p.primeFactors := Nat.mem_primeFactors.mpr ⟨pp,dvd_rfl,pp.ne_zero⟩
    have inside := members p rootPrime
    have ord := pr p inside
    have size := (RepeatedNonleafRoots.root_size pp ord.2.1 ldiv).1
    by_cases db : d=1
    · subst d
      exact RepeatedNonleafRoots.nonleaf glob (by omega) pos (sf.squarefree_of_dvd gdiv) ldiv members
        (by simpa only [src,if_pos rfl,ite_true,b] using RepeatedNonleafRoots.base_large k)
    refine ⟨p,rootPrime,inside,size,Finset.nonempty_iff_ne_empty.mpr ?_⟩
    intro empty
    have res : p%257=1 := by
      simpa only [p,src,if_neg db,b] using (OddFibreResidues.common (by omega : 3≤k) (by omega : 1<d) od).1
    have zero := terminal_form glob (by omega) inside empty ldiv
    by_cases cz : (p+1).factorization 257=0
    · rw [cz,pow_zero,mul_one] at zero
      have := pp.two_le
      omega
    · have hits : 257∣p+1 := zero ▸ dvd_mul_of_dvd_right (dvd_pow_self 257 cz) 2
      omega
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

theorem cost {a k u : ℕ} {P D : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 19≤k) (hu : Odd u) (ha : 0<a)
    (c : Branch) (mandatory : mandatoryCore c⊆P) (sub : D⊆u.divisors)
    (large : ∀d∈D,2^(2*(2^k*d))-1<src (257^(2^k)) d ∨ (src (257^(2^k)) d).Prime) :
    (leaves P).card+D.card+reserve c≤a := by
  obtain ⟨R,card,all⟩ := select_roots pr bal seed hk hu sub large
  have lo : (2:ℕ)^13≤2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [←card]
  apply RepeatedNonleafDesk.reserve_nonleaf pr bal ha mandatory _ (core_cost c)
  intro r hr
  obtain ⟨mem,big,rest⟩ := all r hr
  exact ⟨mem,fun h=>(by have := RepeatedNonleafDesk.core_max c r h; omega),rest⟩


private theorem two_composite {T : Finset ℕ} {F c : ℕ} (G : Forest T F c) (large : 1<F) (np : ¬ F.Prime) :
    2≤(T.filter (fun p=>children T p=∅)).card := by
  classical
  let R := factors T F
  have prod : F=∏v∈R,v := G.root_product
  have bound := RepeatedBaseElevenFork.roots_and_forks_le_leaves G
  change R.card+_≤_ at bound
  by_contra! small
  have ne : R.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh,prod_empty] at prod
    omega
  obtain ⟨p,eq⟩ := card_eq_one.mp (show R.card=1 by have :=card_pos.mpr ne;omega)
  have mem : p∈R := eq ▸ mem_singleton_self _
  have same : F=p := by simpa [eq] using prod
  exact np (same ▸ (G.ordinary p (mem_filter.mp mem).1).1)

theorem budget {a k u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 19≤k) (hu : Odd u) (ha : 0<a)
    (c : Branch) (mandatory : mandatoryCore c⊆P) :
    2*u.divisors.card+1+(∑q∈MovingPrimePositions.chargedPrimes k u,u.factorization q)+reserve c≤a := by
  classical
  let b := (257:ℕ)^(2^k)
  let Z := u.divisors.filter (fun d=>2^(2*(2^k*d))-1<src b d ∨ (src b d).Prime)
  let A := u.divisors \ Z
  let Q := MovingPrimePositions.chargedPrimes k u
  have sub : Q⊆u.primeFactors := filter_subset _ _
  have zm : Z⊆u.divisors := filter_subset _ _
  have ac : A.card+Z.card=u.divisors.card := card_sdiff_add_card_eq_card zm
  have roots := cost pr bal seed hk hu ha c mandatory zm (fun d hd=>(mem_filter.mp hd).2)
  have prime {q : ℕ} (hq : q∈Q) := (Nat.mem_primeFactors.mp (sub hq)).1
  have hu0 : u≠0 := by obtain ⟨x,hx⟩:=hu; omega
  let D := Q.biUnion (MixedFibreLeafCensus.powers u)
  have form {d : ℕ} (hd : d∈D) : ∃q∈Q,∃i<u.factorization q,q^(i+1)=d := by
    obtain ⟨q,hq,inside⟩ := mem_biUnion.mp hd
    obtain ⟨i,hi,eq⟩ := mem_image.mp inside
    exact ⟨q,hq,i,mem_range.mp hi,eq⟩
  have covered : D⊆u.divisors := by
    intro d hd
    obtain ⟨q,hq,i,hi,rfl⟩ := form hd
    exact Nat.mem_divisors.mpr ⟨((prime hq).pow_dvd_iff_le_factorization hu0).mpr hi,hu0⟩
  have nonbase : 1∉D := by
    intro h
    obtain ⟨q,hq,i,_,eq⟩ := form h
    have large := Nat.one_lt_pow (by omega : i+1≠0) (prime hq).one_lt
    omega
  have blocks : (Q:Set ℕ).PairwiseDisjoint (MixedFibreLeafCensus.powers u) := by
    intro q hq r hr ne
    apply disjoint_left.mpr
    intro d h1 h2
    obtain ⟨i,_,di⟩ := mem_image.mp h1
    obtain ⟨j,_,dj⟩ := mem_image.mp h2
    have div : q∣r^(j+1) := by rw [dj,←di]; exact dvd_pow_self _ (by omega)
    exact ne ((Nat.prime_dvd_prime_iff_eq (prime hq) (prime hr)).mp ((prime hq).dvd_of_dvd_pow div))
  have card : D.card=∑q∈Q,u.factorization q := by
    rw [show D=Q.biUnion (MixedFibreLeafCensus.powers u) from rfl,card_biUnion blocks]
    apply sum_congr rfl
    intro q hq
    have inj : Function.Injective (fun i : ℕ=>q^(i+1)) := by
      intro i j eq
      have h := Nat.pow_right_injective (prime hq).two_le eq
      omega
    simp only [MixedFibreLeafCensus.powers,card_image_of_injective _ inj,card_range]

  have base : 1∈Z := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hu0⟩,Or.inl
    (by simpa only [src,if_pos rfl,ite_true,b] using RepeatedNonleafRoots.base_large k)⟩
  have Dz : D⊆Z := by
    intro d hd
    refine mem_filter.mpr ⟨covered hd,Or.inl ?_⟩
    obtain ⟨q,hq,i,_,rfl⟩ := form hd
    have qp := prime hq
    have od := Odd.of_dvd_nat hu (Nat.dvd_of_mem_primeFactors (sub hq))
    have qbig : 2<q := by obtain ⟨v,hv⟩ := od;have := qp.two_le;omega
    have gt := Nat.one_lt_pow (by omega : i+1≠0) qp.one_lt
    simpa only [src,if_neg (show q^(i+1)≠1 by omega),b] using
      RepeatedNonleafRoots.prime_power_large (k:=k) (h:=i) qp qbig
  have apart : Disjoint A D := disjoint_left.mpr (fun _ hA hD=>(mem_sdiff.mp hA).2 (Dz hD))
  have ab : 1∉A := fun h=>(mem_sdiff.mp h).2 base
  have localQ : ∀q∈Q,∀i<u.factorization q,∀(T : Finset ℕ) (c : ℕ),
      Forest T (fibre (257^(2^k)) (q^(i+1))) c → 2≤(T.filter (fun p=>children T p=∅)).card := by
    intro q hq i hi T c G
    obtain ⟨mem,move⟩ := mem_filter.mp hq
    obtain ⟨qp,dv,uz⟩ := Nat.mem_primeFactors.mp mem
    have odd : q≠2 := by intro eq; subst q; obtain ⟨t,ht⟩:=hu; omega
    rcases move with old|⟨p,j,pp,p2,src,cut,hit⟩
    · change Forest T (MixedCyclotomicEleven.value (2*q^(i+1)) (257^(2^k))) c at G
      rw [pow_succ',←Nat.mul_assoc] at G
      exact PrimePower315Leaves.two_leaves i G qp odd hk old
    · have two := qp.two_le
      exact leaf_pair G (by omega) qp (by omega) pp p2 src cut hit
  have leaf := MixedFibreLeafCensus.of_local pr bal seed (by omega) hu
    (union_subset (sdiff_subset : A⊆u.divisors) covered)
    (show 1∉A∪D from fun h=>(mem_union.mp h).elim ab nonbase) (by
      intro d hd T v G
      rcases mem_union.mp hd with left|right
      · have inc := (mem_sdiff.mp left).1
        have db : d≠1 := fun h=>ab (h ▸ left)
        have high := one_lt_fibre (show 1<b from Nat.one_lt_pow (by positivity) (by decide)) (Nat.pos_of_mem_divisors inc)
        apply two_composite G high
        intro primeF
        apply (mem_sdiff.mp left).2
        exact mem_filter.mpr ⟨inc,Or.inr (by simpa only [src,if_neg db,b] using primeF)⟩
      · obtain ⟨q,hq,i,hi,rfl⟩ := form right
        exact localQ q hq i hi T v G)
  change _≤(leaves P).card at leaf
  rw [card_union_of_disjoint apart,card] at leaf
  change _ + _ + (∑q∈Q,u.factorization q) + _≤a
  omega

#print axioms cost
#print axioms budget
end RepeatedAbsoluteCensus

/- The nonbase cyclotomic source is 1 modulo both 257 and 4. Its entire
ordinary forest therefore contains at least two vertices and spends at
least two units of its dyadic allocation. -/
namespace RepeatedLocalDyadicFloor
open Finset LargestChildForest BinaryFibreFactorization

theorem two_vertices {T : Finset ℕ} {F c : ℕ} (G : Forest T F c) (large : 1<F)
    (z : F%257=1) (four : F%4=1) : 2≤T.card := by
  classical
  let R := factors T F
  have prod : F=∏p∈R,p := G.root_product
  have sub : R⊆T := filter_subset _ _
  have ne : R.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,prod_empty] at prod
    omega
  by_contra! bad
  have cr := card_le_card sub
  obtain ⟨p,one⟩ := card_eq_one.mp (show R.card=1 by have := card_pos.mpr ne;omega)
  have eq : F=p := by simpa [one] using prod
  have mem : p∈R := one ▸ mem_singleton_self _
  have all : R=T := eq_of_subset_of_card_le sub (by have := card_pos.mpr ne;omega)
  have ts : T={p} := all.symm.trans one
  have pm := sub mem
  have ord := G.ordinary p pm
  have pp := ord.1
  have p2 : p≠2 := ord.2.1
  rw [eq] at z four large
  have empty : children T p=∅ := eq_empty_iff_forall_notMem.mpr (by
    intro q h
    obtain ⟨inside,dv⟩ := mem_filter.mp h
    have same : q=p := mem_singleton.mp (ts ▸ inside)
    subst q
    exact pp.not_dvd_one ((Nat.dvd_add_right dvd_rfl).mp dv))
  have val : (p+1).factorization 2=1 := by
    have lo : 1≤(p+1).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp (by omega : 2∣p+1)
    have no : ¬(2:ℕ)^2∣p+1 := by change ¬4∣p+1;omega
    have high : ¬2≤(p+1).factorization 2 := mt
      (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p) (k:=2)).mpr no
    omega
  have shape : p+1=2*257^((p+1).factorization 257) := by
    simpa only [empty,prod_empty,mul_one,val,pow_one] using G.shift_product p pm
  by_cases cz : (p+1).factorization 257=0
  · rw [cz,pow_zero,mul_one] at shape
    omega
  · have hits : 257∣p+1 := shape ▸ dvd_mul_of_dvd_right (dvd_pow_self 257 cz) 2
    omega

theorem shift_budget {k d : ℕ} {T : Finset ℕ} {c : ℕ} (hk : 3≤k) (hd : 1<d) (odd : Odd d)
    (G : Forest T (fibre (257^(2^k)) d) c) : 2≤∑p∈T,(p+1).factorization 2 := by
  let F := fibre (257^(2^k)) d
  have big : 1<F := one_lt_fibre (Nat.one_lt_pow (by positivity) (by decide)) (by omega)
  have ⟨z,mod⟩ := OddFibreResidues.common hk hd odd
  change F%257=1 at z
  change 2048∣F-1 at mod
  have four : F%4=1 := by omega
  have count := two_vertices G big z four
  calc
    2≤T.card := count
    _=∑p∈T,(1:ℕ) := by simp
    _≤_ := by
      apply sum_le_sum
      intro p hp
      obtain ⟨q,hq⟩ := (G.ordinary p hp).1.odd_of_ne_two (G.ordinary p hp).2.1
      exact (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp ⟨q+1,by omega⟩

#print axioms two_vertices
#print axioms shift_budget
end RepeatedLocalDyadicFloor

/- A signed cyclotomic normalization is sufficient for either orientation
of the two Euler windows. Its leading coefficient is a power of 257. -/
namespace RepeatedSignedTransfer

theorem deficit {M γ : ℚ} {s t c : ℕ} (mass : 1≤ M ∧ M≤2) (shape : 0<γ ∧ γ<2)
    (units : 2≤ s) (eq : M*γ*(257:ℚ)^t=2^s*257^c) :
    c<t ∧ M*γ*(257:ℚ)^(t-c)=2^s := by
  have pm : 0<M := by linarith only [mass.1]
  have cap : M*γ<4 := (mul_le_mul_of_nonneg_right mass.2 shape.1.le).trans_lt (by linarith only [shape.2])
  have ht : 0<(257:ℚ)^t := by positivity
  have low : (4:ℚ)≤2^s := by
    calc
      4=(2:ℚ)^2 := by norm_num
      _≤_ := pow_le_pow_right₀ (by norm_num) units
  have small : c<t := by
    by_contra! wrong
    have larger := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤257) wrong
    have le := mul_le_mul low larger ht.le (by positivity)
    have lt := mul_lt_mul_of_pos_right cap ht
    linarith only [eq,le,lt]
  refine ⟨small,?_⟩
  apply mul_right_cancel₀ (by positivity : (257:ℚ)^c≠0)
  rw [mul_assoc (M*γ),←pow_add,show t-c+c=t by omega]
  exact eq

theorem normalize {M R γ δ : ℚ} {s k : ℕ} (mass : 1≤ M ∧ M≤2)
    (rad : 0<δ ∧ δ≤1) (tiny : 1-δ/16≤γ ∧ γ≤1+δ/16)
    (band : 1+δ<R ∧ R<2-δ) (eq : (γ*M*R)*(2:ℚ)^k=2^s) :
    s=k+1 ∧ γ*M*R=2 := by
  have gm : 0≤γ := by linarith only [tiny.1,rad.2]
  have pm : 0<M := by linarith only [mass.1]
  have pr : 0<R := by linarith only [rad.1,band.1]
  have low : 1<γ*M*R := by
    calc
      1<(1-δ/16)*(1+δ) := by
        nlinarith only [mul_nonneg rad.1.le (sub_nonneg.mpr rad.2),rad.1]
      _≤γ*R := mul_le_mul tiny.1 band.1.le (by linarith only [rad.1]) gm
      _≤_ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right gm mass.1) pr.le
  have high : γ*M*R<4 := by
    calc
      _≤((1+δ/16)*2)*(2-δ) := by gcongr <;> linarith [mass.2,tiny.1,tiny.2,band.2,rad.2]
      _<4 := by nlinarith only [sq_nonneg δ,rad.1]
  have hp : 0<(2:ℚ)^k := by positivity
  have same : s=k+1 := by
    rcases lt_trichotomy s (k+1) with less|same|more
    · have pow := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show s≤ k by omega)
      rw [←eq] at pow
      nlinarith only [pow,mul_pos (sub_pos.mpr low) hp]
    · exact same
    · have pow := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show k+2≤ s by omega)
      rw [←eq,pow_add] at pow
      norm_num at pow
      nlinarith only [pow,mul_pos (sub_pos.mpr high) hp]
  rw [same,pow_succ] at eq
  refine ⟨same,?_⟩
  exact mul_right_cancel₀ hp.ne' (by linarith only [eq])

theorem windows {M N R γ x y δ : ℚ} (mass : 1≤ M ∧ M≤2) (other : 1≤ N ∧ N≤2)
    (rad : 0<δ ∧ δ≤1) (tiny : 1-δ/16≤γ ∧ γ≤1+δ/16)
    (sx : 0≤ x ∧ x≤δ/16) (sy : 0≤ y ∧ y≤δ/16) (band : 1<R ∧ R<2)
    (main : γ*M*R=2) (total : M*N*(1+x)*(1+y)=2) :
    2/R-δ<M ∧ M<2/R+δ ∧ R-δ<N ∧ N<R+δ := by
  have pm : 0<M := by linarith only [mass.1]
  have pr : 0<R := by linarith only [band.1]
  have split : 2/R=γ*M := (div_eq_iff pr.ne').mpr main.symm
  have complement : N*(1+x)*(1+y)=γ*R := by
    apply mul_left_cancel₀ pm.ne'
    linear_combination total-main
  have close (q : ℚ) (hq : 0≤ q ∧ q≤2) : -δ/8≤ q*(γ-1) ∧ q*(γ-1)≤δ/8 := by
    have lo := mul_le_mul_of_nonneg_left tiny.1 hq.1
    have hi := mul_le_mul_of_nonneg_left tiny.2 hq.1
    have bound := mul_nonneg (sub_nonneg.mpr hq.2) rad.1.le
    constructor <;> nlinarith only [lo,hi,bound]
  have hM := close M ⟨pm.le,mass.2⟩
  have hR := close R ⟨pr.le,band.2.le⟩
  have xy : x*y≤ x := mul_le_of_le_one_right sx.1 (by linarith only [sy.2,rad.2])
  have nonneg : 0≤ x+y+x*y := by nlinarith only [sx.1,sy.1,mul_nonneg sx.1 sy.1]
  have upper : N*(x+y+x*y)≤3*δ/8 := by
    calc
      _≤2*(3*δ/16) := mul_le_mul other.2 (by linarith only [xy,sx.2,sy.2]) nonneg (by norm_num)
      _=_ := by ring
  have loss := mul_nonneg (by linarith only [other.1] : 0≤ N) nonneg
  have comp : N-R=R*(γ-1)-N*(x+y+x*y) := by linear_combination complement
  rw [split]
  constructor
  · nlinarith only [hM.2,rad.1]
  constructor
  · nlinarith only [hM.1,rad.1]
  constructor
  · linarith only [comp,hR.1,upper,rad.1]
  · linarith only [comp,hR.2,loss,rad.1]

#print axioms deficit
#print axioms normalize
#print axioms windows
end RepeatedSignedTransfer

/- Every closed source with a two-unit dyadic floor and a small signed
normalization error falls under the same all-support integer-window census. -/
namespace RepeatedIndexWindowCost
open Finset RepeatedSource257 RepeatedDyadicTransfer
private abbrev δ : ℚ := 1/2^36

private theorem band (d : ℕ) (dp : 1≤ d) (dw : d≤1024) :
    1+δ<(257:ℚ)^d/2^(Nat.log2 (257^d)) ∧ (257:ℚ)^d/2^(Nat.log2 (257^d))<2-δ := by
  obtain ⟨lo,hi⟩ := dyadic_table ⟨d,by omega⟩ dp
  let k := Nat.log2 (257^d)
  change (2^36+1)*2^k<2^36*257^d at lo
  change 2^36*257^d<(2^37-1)*2^k at hi
  have qlo : ((2:ℚ)^36+1)*2^k<2^36*257^d := by exact_mod_cast lo
  have qhi : (2:ℚ)^36*257^d<(2^37-1)*2^k := by norm_num1 at hi ⊢;exact_mod_cast hi
  have kp : 0<(2:ℚ)^k := by positivity
  change 1+δ<(257:ℚ)^d/2^k ∧ (257:ℚ)^d/2^k<2-δ
  unfold δ
  constructor
  · apply (lt_div_iff₀ kp).mpr;norm_num1 at qlo ⊢;linarith only [qlo]
  · apply (div_lt_iff₀ kp).mpr;norm_num1 at qhi ⊢;linarith only [qhi]

theorem cost {a e t s c : ℕ} {P T : Finset ℕ} {γ : ℚ} (ha : 40≤ a) (he : 40≤ e)
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (sub : T⊆P) (closed : ∀p∈P,∀q∈P,q∣p+1 → (p∈T ↔ q∈T))
    (tiny : |γ-1|≤1/2^84) (units : 2≤ s)
    (eq : (∏p∈T,((p:ℚ)+1)/(p:ℚ))*γ*(257:ℚ)^t=2^s*257^c)
    (reject : ¬HasLayerTenWindow P) : 1025≤ t-c ∧ 8206≤ s := by
  let M := ∏p∈T,((p:ℚ)+1)/(p:ℚ)
  let N := ∏p∈P\T,((p:ℚ)+1)/(p:ℚ)
  let x := 1/(2:ℚ)^a
  let y := 1/(257:ℚ)^e
  have rad : 0<δ ∧ δ≤1 := by norm_num [δ]
  have sx := power_small ha
  have sy := repeated_small he
  obtain ⟨m1,n1,total⟩ := full_mass sub pr bal
  change 1≤ M at m1
  change 1≤ N at n1
  change M*N*(1+x)*(1+y)=2 at total
  have mn : 0≤ M*N := mul_nonneg (by linarith only [m1]) (by linarith only [n1])
  have cap : M*N≤2 := by
    calc
      _≤ M*N*(1+x) := le_mul_of_one_le_right mn (by linarith only [sx.1])
      _≤ M*N*(1+x)*(1+y) := le_mul_of_one_le_right (mul_nonneg mn (by linarith only [sx.1])) (by linarith only [sy.1])
      _=_ := total
  have m2 : M≤2 := (le_mul_of_one_le_right (by linarith only [m1] : 0≤ M) n1).trans cap
  have n2 : N≤2 := (le_mul_of_one_le_left (by linarith only [n1] : 0≤ N) m1).trans cap
  obtain ⟨xl,xr⟩ := abs_le.mp tiny
  have shape : 0<γ ∧ γ<2 := by constructor <;> linarith only [xl,xr]
  have narrow : 1-δ/16≤γ ∧ γ≤1+δ/16 := by unfold δ;constructor <;> linarith only [xl,xr]
  obtain ⟨less,defeq⟩ := RepeatedSignedTransfer.deficit ⟨m1,m2⟩ shape units eq
  let D := t-c
  have dl : 1≤ D := by dsimp [D];omega
  have enough : 1025≤ D := by
    by_contra! dw
    let k := Nat.log2 (257^D)
    let R := (257:ℚ)^D/2^k
    have high := band D dl (by omega)
    change 1+δ<R ∧ R<2-δ at high
    have kp : 0<(2:ℚ)^k := by positivity
    have prod : (γ*M*R)*(2:ℚ)^k=2^s := by
      rw [mul_assoc (γ*M),show R*(2:ℚ)^k=257^D from div_mul_cancel₀ _ kp.ne',mul_comm γ M]
      exact defeq
    have mid := (RepeatedSignedTransfer.normalize ⟨m1,m2⟩ rad narrow high prod).2
    have ans := RepeatedSignedTransfer.windows ⟨m1,m2⟩ ⟨n1,n2⟩ rad narrow ⟨sx.1.le,sx.2⟩ ⟨sy.1.le,sy.2⟩
      ⟨by linarith only [high.1,rad.1],by linarith only [high.2,rad.1]⟩ mid total
    exact reject ⟨T,sub,closed,D,dl,by omega,ans⟩
  have three : (3/4:ℚ)≤ M*γ := (by linarith only [xl] : (3/4:ℚ)≤γ).trans (le_mul_of_one_le_left shape.1.le m1)
  have power := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤257) enough
  have bound := mul_le_mul three power (by positivity : 0≤(257:ℚ)^1025) (mul_nonneg (by linarith only [m1]) shape.1.le)
  have numeric : (2:ℚ)^8205<(3/4)*(257:ℚ)^1025 := by
    have n : 4*(2:ℕ)^8205<3*257^1025 := by decide +kernel
    have q : (4:ℚ)*2^8205<3*257^1025 := by exact_mod_cast n
    calc
      (2:ℚ)^8205 < (3*(257:ℚ)^1025)/4 := (lt_div_iff₀ (by decide : (0:ℚ)<4)).2 (by simpa only [mul_comm ((2:ℚ)^8205) 4] using q)
      _ = (3/4)*(257:ℚ)^1025 := by rw [div_mul_eq_mul_div]
  have strict : (2:ℚ)^8205<2^s := by rw [←defeq];exact numeric.trans_le bound
  exact ⟨enough,(pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp strict⟩

#print axioms cost
end RepeatedIndexWindowCost

/- The finite joint census applies separately to every cyclotomic divisor
fibre of the repeated 257 source. The corresponding dyadic costs add on
their pairwise disjoint ordinary descendant sets. -/
namespace RepeatedDivisorCostGlobal
open Finset LargestChildForest RepeatedSource257 BinaryFibreFactorization MixedFibreLeafCensus

theorem budget {a k u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 6≤k) (hu : Odd u) (ha : 40≤a)
    (reject : ¬HasLayerTenWindow P) : 8206*u.divisors.card≤a+1 := by
  classical
  let b := (257:ℕ)^(2^k)
  let T := fun d=>descendants P (src b d)
  let S := fun d=>∑p∈T d,(p+1).factorization 2
  let C := fun d=>∑p∈T d,(p+1).factorization 257
  let M := fun d=>∏p∈T d,((p:ℚ)+1)/(p:ℚ)
  have ht : 0<(2:ℕ)^k := by positivity
  have hu0 : u≠0 := by obtain ⟨v,h⟩:=hu;omega
  have he := Nat.mul_pos ht (Nat.pos_of_ne_zero hu0)
  have t40 : 40≤(2:ℕ)^k := (by decide : 40≤2^6).trans (Nat.pow_le_pow_right (by decide) hk)
  have e40 := t40.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hu0))
  have hb : 1<b := Nat.one_lt_pow ht.ne' (by decide)
  have sf : Squarefree (b^u+1) := by simpa only [b,←pow_mul] using source_squarefree pr bal he
  obtain ⟨baseEq,baseLarge,baseOdd,_,_⟩ := base_source ht hu
  have even : 2∣b+1 := ⟨_,baseEq.symm⟩
  have baseMem : 1∈u.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hu0⟩
  have divs (d : ℕ) (hd : d∈u.divisors) : src b d∣1+257^(2^k*u) := by
    rw [pow_mul,add_comm,product_fibres hb hu]
    exact (src_dvd hb even).trans (dvd_prod_of_mem (fibre b) hd)
  have cop : (u.divisors : Set ℕ).Pairwise (fun i j=>(src b i).Coprime (src b j)) := by
    intro i hi j hj ne
    exact ((coprime_fibres hb hu sf hi hj ne).of_dvd_left (src_dvd hb even)).of_dvd_right (src_dvd hb even)
  have disj : (u.divisors : Set ℕ).PairwiseDisjoint T := by
    intro i hi j hj ne
    exact RepeatedSourceDisjoint.disjoint pr bal (divs i hi) (divs j hj) (cop hi hj ne)
  have localCost (d : ℕ) (hd : d∈u.divisors) : 8206≤S d+(if d=1 then 1 else 0) := by
    have closed := fun p (hp:p∈P) q (hq:q∈P) (edge:q∣p+1)=>edge_iff pr bal (divs d hd) hp hq edge
    have sub : T d⊆P := filter_subset _ _
    by_cases db : d=1
    · subst d
      obtain ⟨_,sp,ident⟩ := base_identity pr bal ht hu rfl
      have n : (2:ℕ)^84≤b := by
        calc
          _≤257^40 := by decide +kernel
          _≤_ := Nat.pow_le_pow_right (by decide) t40
      have tiny : |(1+1/(257:ℚ)^(2^k))-1|≤1/2^84 := by
        rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast n)
      have eq : M 1*(1+1/(257:ℚ)^(2^k))*257^(2^k)=2^(S 1+1)*257^(C 1) := by
        simpa only [M,S,C,T,src,if_pos rfl,ite_true,b,mul_comm (1+1/(257:ℚ)^(2^k))] using ident
      have units : 2≤S 1+1 := by
        have hh : 0<S 1 := by simpa only [S,T,src,if_pos rfl,ite_true,b] using sp
        omega
      have h := (RepeatedIndexWindowCost.cost ha e40 pr bal sub closed tiny units eq reject).2
      simpa only [if_pos rfl,ite_true] using h
    have low : 1<src b d := by simpa [src,db] using one_lt_fibre hb (Nat.pos_of_mem_divisors hd)
    have notwo : ¬2∣src b d := by
      have cf := coprime_fibres hb hu sf hd baseMem db
      rw [fibre_one hb] at cf
      intro h
      exact Nat.prime_two.not_dvd_one (cf.gcd_eq_one ▸ Nat.dvd_gcd (h.trans (src_dvd hb even)) even)
    have noz : ¬257∣src b d := by
      intro h
      have wrong := h.trans (divs d hd)
      have pow := dvd_pow_self 257 he.ne'
      omega
    have od := Odd.of_dvd_nat hu (Nat.dvd_of_mem_divisors hd)
    have dp := Nat.pos_of_mem_divisors hd
    have G := RepeatedDivisorForest.actual pr bal he seed (divs d hd) notwo noz low
    have units : 2≤S d := RepeatedLocalDyadicFloor.shift_budget (k:=k) (by omega) (by omega) od
      (by simpa only [src,if_neg db,b,T] using G)
    let γ := ((fibre b d:ℕ):ℚ)/(257:ℚ)^(2^k*d.totient)
    have tiny : |γ-1|≤1/2^84 := by
      simpa only [γ,b,Nat.cast_pow,Nat.cast_ofNat,pow_mul] using
        RepeatedUniformEnvelope.repeated_precision (by omega : 4≤k) od
    have ident := euler_mass pr bal (divs d hd) notwo noz
    change M d=2^(S d)*257^(C d)/(src b d:ℕ) at ident
    have ne : ((fibre b d:ℕ):ℚ)≠0 := by exact_mod_cast (by have := one_lt_fibre hb dp;omega : fibre b d≠0)
    have eq : M d*γ*(257:ℚ)^(2^k*d.totient)=2^(S d)*257^(C d) := by
      rw [ident,show src b d=fibre b d by simp [src,db]]
      dsimp only [γ]
      field_simp
    have win := (RepeatedIndexWindowCost.cost ha e40 pr bal sub closed tiny units eq reject).2
    simpa only [if_neg db,add_zero] using win
  have total := Finset.sum_le_sum localCost
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at total
  have one : (∑d∈u.divisors,if d=1 then (1:ℕ) else 0)=1 := by simp [baseMem]
  rw [one] at total
  have combined : (∑d∈u.divisors,S d)=∑p∈u.divisors.biUnion T,(p+1).factorization 2 := by
    rw [sum_biUnion disj]
  have subset : u.divisors.biUnion T⊆P := by
    intro p h
    obtain ⟨d,_,mem⟩ := mem_biUnion.mp h
    exact (mem_filter.mp mem).1
  have charge := sum_le_sum_of_subset_of_nonneg (f:=fun p:ℕ=>(p+1).factorization 2) subset (fun _ _ _=>Nat.zero_le _)
  rw [SharpBinaryAllocationWide.dyadic_budget pr bal (by omega : 0<a),←combined] at charge
  have scaled : 8206*u.divisors.card ≤ (∑d∈u.divisors,S d)+1 := by
    simpa only [Nat.cast_id,Nat.mul_comm] using total
  exact scaled.trans (Nat.add_le_add_right charge 1)

#print axioms budget
end RepeatedDivisorCostGlobal
