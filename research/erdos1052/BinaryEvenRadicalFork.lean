import RepeatedDivisorCostBundle
import RepeatedTerminalDigitObstruction

/-! Every even-support binary divisor fibre forces branching when it has a single root. -/
namespace BinaryEvenRadicalFork
open Finset LargestChildForest BinaryFibreFactorization

private theorem doublePow (s : ℕ) (pos : 0<s) : 2^s=2*2^(s-1) := by
  rw [←Nat.pow_succ',show (s-1).succ=s by omega]

private theorem odd_form (s v : ℕ) (pos : 0<s) : Odd (1+2^s*v) := by
  refine ⟨2^(s-1)*v,?_⟩
  rw [doublePow s pos];ring

set_option maxHeartbeats 2400000 in
/-- The exceptional odd part after L-1 unary halvings is (K+1)/2.
Its next odd part is (K+3)/4, a composite divisible by 3. -/
theorem arithmetic_fork {P : Finset ℕ} {F c L A : ℕ} (G : Forest P F c)
    (size : 3≤L) (root : 1+2^L*(1+2^L*A)∈P)
    (z : 257∣1+2^L*A) (three : 3∣1+2^L*A) :
    ∃p∈P,∃r∈P,∃s∈P,r∣p+1 ∧ s∣p+1 ∧ r<s := by
  classical
  by_contra noFork
  have go {p q b : ℕ} (inside : p∈P) (big : 1<q) (odd : Odd q)
      (eq : p+1=2^b*q) (free : ¬257∣p+1) : q∈P := by
    by_contra notIn
    obtain ⟨r,hr,s,hs,rd,sd,lt⟩ := PrimeIndexFirstBranch.pair_at_exit G inside notIn big odd eq free
    exact noFork ⟨p,inside,r,hr,s,hs,rd,sd,lt⟩
  let K := 1+2^L*A
  have kp : 0<K := by dsimp only [K];positivity
  have divz : 257∣K := z
  have free (s : ℕ) : ¬257∣(1+2^s*K)+1 := by
    have dv : 257∣2^s*K := dvd_mul_of_dvd_right divz _
    rw [show (1+2^s*K)+1=2^s*K+2 by ring,Nat.dvd_add_right dv]
    decide
  have visit (i : ℕ) (hi : i<L) : 1+2^(L-i)*K∈P := by
    induction i with
    | zero => simpa only [Nat.sub_zero] using root
    | succ i ih =>
      have pos : 0<L-(i+1) := by clear * - hi;omega
      apply go (p:=1+2^(L-i)*K) (q:=1+2^(L-(i+1))*K) (b:=1) (ih (by exact Nat.lt_of_succ_lt hi)) (by exact Nat.lt_add_of_pos_right (Nat.mul_pos (by positivity) kp))
        (odd_form _ K pos) _ (free _)
      rw [show L-i=(L-(i+1))+1 by clear * - hi;omega,pow_succ',pow_one]
      ring
  have before : 1+2*K∈P := by
    simpa only [show L-(L-1)=1 by clear * - size;omega,pow_one] using visit (L-1) (by clear * - size;omega)
  let H := 2^(L-2)*A
  have representation : K=1+4*H := by
    dsimp only [K,H]
    rw [show L=(L-2)+2 by clear * - size;omega] at ⊢ 
    simp only [Nat.add_sub_cancel,pow_add,pow_two]
    ring
  have positive := Nat.le_of_dvd kp divz
  have middle := go (q:=1+2*H) (b:=2) before (by clear * - representation positive;omega) (by exact ⟨H,by ring⟩)
    (by rw [representation];ring) (by simpa only [pow_one] using free 1)
  have unmarked : ¬257∣(1+2*H)+1 := by
    intro hit
    have twice := dvd_mul_of_dvd_right hit 2
    have eq : 2*((1+2*H)+1)=K+3 := by rw [representation];ring
    rw [eq,Nat.dvd_add_right divz] at twice
    exact (by decide : ¬257∣3) twice
  have last := go (q:=1+H) (b:=1) middle (by clear * - representation positive;omega) (odd_form _ _ (by clear * - size;omega : 0<L-2))
    (by simp only [pow_one];ring) unmarked
  have eq3 : 4*(1+H)=K+3 := by rw [representation];ring
  have k3 : 3∣K := three
  have multi3 : 3∣4*(1+H) := eq3.symm ▸ dvd_add k3 (dvd_refl 3)
  have mem3 := (Nat.prime_three.dvd_mul.mp multi3).resolve_left (by decide : ¬3∣4)
  have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (G.ordinary _ last).1).mp mem3
  clear * - eq representation positive
  omega

#print axioms arithmetic_fork

open Polynomial ArithmeticFunction UniqueFactorizationMonoid
open private OddFibreResidues.cast_fibre OddFibreResidues.not_power from DivisorFibreLeafCensus

private theorem eval_minus_one {r : ℕ} (odd : Odd r) (big : 1<r) (mu : ArithmeticFunction.moebius r=1) :
    (cyclotomic (2*r) ℤ).eval (-1)=1 := by
  have notPow {p : ℕ} (hp : p.Prime) (k : ℕ) : p^k≠r := by
    rintro rfl
    by_cases zero : k=0
    · simp [zero] at big
    rw [moebius_apply_prime_pow hp zero] at mu
    split_ifs at mu <;> omega
  have oddPrime : ¬2∣r := by obtain ⟨h,hh⟩:=odd;omega
  have same := congrArg (fun f : ℤ[X]=>f.eval (-1))
    (cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two oddPrime ℤ)
  simp only [expand_eval,neg_one_sq,eval_mul,Nat.mul_comm r 2,eval_one_cyclotomic_not_prime_pow notPow] at same
  have r3 : 2<r := by obtain ⟨h,hh⟩:=odd;omega
  have a := cyclotomic_pos (by omega : 2<2*r) (-1:ℤ)
  have b := cyclotomic_pos r3 (-1:ℤ)
  nlinarith [mul_nonneg (by linarith : 0≤(cyclotomic (2*r) ℤ).eval (-1)-1) (by linarith : 0≤(cyclotomic r ℤ).eval (-1)-1)]

theorem fork {t r c : ℕ} {P : Finset ℕ} (todd : Odd t) (rodd : Odd r) (big : 1<r)
    (mu : ArithmeticFunction.moebius r=1) (G : Forest P (fibre (256^t) r) c) (head : fibre (256^t) r∈P) :
    ∃p∈P,∃q∈P,∃s∈P,q∣p+1 ∧ s∣p+1 ∧ q<s := by
  let B := 256^t
  let F := fibre B r
  have tp : 0<t := by obtain ⟨v,hv⟩:=todd;omega
  have large : 1<B := Nat.one_lt_pow tp.ne' (by decide)
  have src : B=2^(8*t) := by dsimp [B];rw [pow_mul];rfl
  have mod3 : F%3=1 := by
    have cast : ((F:ℕ):ZMod 3)=1 := by
      rw [show F=fibre B r from rfl,OddFibreResidues.cast_fibre B r 3 large.le]
      have b3 : (B:ZMod 3)=1 := by simp only [B,Nat.cast_pow,Nat.cast_ofNat,show (256:ZMod 3)=1 by decide,one_pow]
      rw [b3,eval_one_cyclotomic_not_prime_pow (OddFibreResidues.not_power big rodd)]
    exact (ZMod.natCast_eq_natCast_iff _ 1 _).mp (by simpa using cast)
  have mod257 : F%257=1 := by
    have cast : ((F:ℕ):ZMod 257)=1 := by
      rw [show F=fibre B r from rfl,OddFibreResidues.cast_fibre B r 257 large.le]
      have base : (B:ZMod 257) = -1 := by
        simp only [B,Nat.cast_pow,Nat.cast_ofNat,show (256:ZMod 257) = -1 by decide,todd.neg_one_pow]
      rw [base]
      have raw := cyclotomic.eval_apply (-1:ℤ) (2*r) (Int.castRingHom (ZMod 257))
      simpa only [eval_minus_one rodd big mu,Int.coe_castRingHom,Int.cast_neg,Int.cast_one] using raw
    exact (ZMod.natCast_eq_natCast_iff _ 1 _).mp (by simpa using cast)
  have sq : (B:ZMod (B^2))^2=0 := by simpa only [←Nat.cast_pow] using (ZMod.natCast_self (B^2))
  have linear := RepeatedFibreFirstDigit.linear (A:=ZMod (B^2)) large sq rodd
  rw [mu,Int.cast_one,one_mul] at linear
  have congr : F≡1+B [MOD B^2] := (ZMod.natCast_eq_natCast_iff _ (1+B) _).mp (by simpa [F] using linear)
  have hb2 : 2≤B := by omega
  have ltSq : 1+B<B^2 := by nlinarith only [hb2,Nat.mul_le_mul_right B hb2]
  have rem : F%(B^2)=1+B := by
    change F%(B^2)=(1+B)%(B^2) at congr
    rwa [Nat.mod_eq_of_lt ltSq] at congr
  let A := F/(B^2)
  have raw := Nat.mod_add_div F (B^2)
  rw [rem] at raw
  have shape : F=1+B*(1+B*A) := calc
    F=(1+B)+B^2*(F/B^2) := raw.symm
    _=1+B*(1+B*A) := by dsimp only [A];ring
  have fre {p : ℕ} (hp : p.Prime) (two : p≠2) (modu : F%p=1) : p∣1+B*A := by
    have res : 1≡F [MOD p] := (Nat.mod_eq_of_lt hp.one_lt).trans modu.symm
    have dv := res.dvd'
    have eq : F-1=B*(1+B*A) := by omega
    rw [eq] at dv
    exact (hp.dvd_mul.mp dv).resolve_left (fun wrong => two
      ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (src ▸ wrong))))
  have d3 := fre Nat.prime_three (by decide) mod3
  have d257 := fre (by norm_num : Nat.Prime 257) (by decide) mod257
  have realHead : 1+B*(1+B*A)∈P := shape ▸ head
  rw [src] at realHead d3 d257
  exact arithmetic_fork G (by omega : 3≤8*t) realHead d257 d3

#print axioms fork

open private RepeatedAbsoluteCensus.two_composite from RepeatedDivisorCostBundle

/-- Every nontrivial divisor with positive radical Möbius sign forces
at least two actual ordinary leaves, regardless of the local 257 charge. -/
theorem two_leaves {d c : ℕ} {P : Finset ℕ} (big : 1<d) (odd : Odd d)
    (mu : ArithmeticFunction.moebius (radical d)=1) (G : Forest P (fibre 256 d) c) :
    2≤(P.filter fun p=>children P p=∅).card := by
  classical
  let F := fibre 256 d
  have large : 1<F := one_lt_fibre (by decide) (by omega)
  by_cases prime : F.Prime
  · have prod : F=∏p∈factors P F,p := G.root_product
    have ne : (factors P F).Nonempty := by
      by_contra wrong
      rw [not_nonempty_iff_eq_empty.mp wrong,prod_empty] at prod
      omega
    obtain ⟨p,hp⟩ := ne
    obtain ⟨pm,pd⟩ := mem_filter.mp hp
    have same := (Nat.prime_dvd_prime_iff_eq (G.ordinary _ pm).1 prime).mp pd
    have head : F∈P := same ▸ pm
    change Forest P F c at G
    have fact := fibre_radical 256 (by omega : 0<d)
    change F=_ at fact
    have rd : radical d∣d := radical_dvd_self
    have td : d/radical d∣d := ⟨radical d,(Nat.div_mul_cancel rd).symm⟩
    obtain ⟨v,hv,q,hq,s,hs,qv,sv,lt⟩ := fork (Odd.of_dvd_nat odd td) (Odd.of_dvd_nat odd rd)
      (Nat.one_lt_radical_iff.mpr big) mu (fact ▸ G) (fact ▸ head)
    have roots : 0<(factors P F).card := card_pos.mpr ⟨p,hp⟩
    have forked : 1<(children P v).card := one_lt_card.mpr
      ⟨q,mem_filter.mpr ⟨hq,qv⟩,s,mem_filter.mpr ⟨hs,sv⟩,lt.ne⟩
    have branching : 0<(P.filter fun v=>1<(children P v).card).card := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,forked⟩⟩
    have bound := RepeatedBaseElevenFork.roots_and_forks_le_leaves G
    omega
  · exact RepeatedAbsoluteCensus.two_composite G large prime

#print axioms two_leaves

private theorem restricted {P : Finset ℕ} {F c : ℕ} (G : Forest P F c) :
    let T := Fixed257CanonicalFibre.descendants P F
    Forest T F (1+∑p∈T,(p+1).factorization 257) ∧
      ∀p∈T,children T p=children P p := by
  classical
  let T := Fixed257CanonicalFibre.descendants P F
  have subset : T⊆P := filter_subset _ _
  have edges (p : ℕ) (mem : p∈T) : children T p=children P p := by
    ext q
    constructor
    · intro h
      obtain ⟨inside,dv⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨subset inside,dv⟩
    · intro h
      obtain ⟨inside,dv⟩ := mem_filter.mp h
      obtain ⟨pm,r,rm,rd,path⟩ := mem_filter.mp mem
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨inside,r,rm,rd,path.tail ⟨pm,inside,dv⟩⟩,dv⟩
  have roots : factors T F=factors P F := by
    ext r
    constructor
    · intro h
      obtain ⟨mem,dv⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨subset mem,dv⟩
    · intro h
      obtain ⟨mem,dv⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem,r,mem,dv,Relation.ReflTransGen.refl⟩,dv⟩
  refine ⟨⟨fun p hp=>G.ordinary p (subset hp),roots ▸ G.root_product,?_,?_,?_,rfl⟩,edges⟩
  · intro p hp
    rw [edges p hp]
    exact G.shift_product p (subset hp)
  · intro r hr p hp q hq
    exact G.owner r (subset hr) p (subset hp) q (subset hq)
  · intro r hr p hp
    exact G.root_free r (roots ▸ hr) p (subset hp)

open private Fixed257ActualDivisorCount.binary_eq Fixed257ActualDivisorCount.no_two from Fixed257ActualDivisorCount

theorem original_leaf_count {m e : ℕ} {P : Finset ℕ} (odd : Odd m) (he : 0<e)
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (seed : (2^(8*m)+1).factorization 257=1) :
    let D := m.divisors.erase 1
    D.card+(D.filter (fun d=>ArithmeticFunction.moebius (radical d)=1)).card ≤ (P.filter (fun p=>children P p=∅)).card := by
  classical
  let D := m.divisors.erase 1
  let T := fun d=>Fixed257CanonicalFibre.descendants P (fibre 256 d)
  let L := fun d=>(T d).filter fun p=>children P p=∅
  have divides (d : ℕ) (hd : d∈m.divisors) : fibre 256 d∣2^(8*m)+1 := by
    rw [Fixed257ActualDivisorCount.binary_eq,product_fibres (by decide : 1<256) odd]
    exact dvd_prod_of_mem _ hd
  have sf := Fixed257ActualDivisorCount.seed_squarefree odd pr bal seed
  have costs (d : ℕ) (hd : d∈D) : 1+(if ArithmeticFunction.moebius (radical d)=1 then 1 else 0)≤(L d).card := by
    have dm := mem_of_mem_erase hd
    have ne := ne_of_mem_erase hd
    have od := Odd.of_dvd_nat odd (Nat.dvd_of_mem_divisors dm)
    have pos := Nat.pos_of_mem_divisors dm
    have cop := coprime_fibres (by decide : 1<256) odd sf dm (Nat.one_mem_divisors.mpr odd.pos.ne') ne
    rw [fibre_one (by decide : 1<256)] at cop
    have nz : ¬257∣fibre 256 d := (by norm_num : Nat.Prime 257).coprime_iff_not_dvd.mp cop.symm
    have two : ¬2∣fibre 256 d := fun h=>Fixed257ActualDivisorCount.no_two odd (h.trans (divides d dm))
    have G := forest_of_balance pr bal he seed (divides d dm) two nz
    obtain ⟨localG,edges⟩ := restricted G
    have equal : L d=(T d).filter (fun p=>children (T d) p=∅) :=
      filter_congr fun p hp=>by rw [edges p hp]
    rw [equal]
    split_ifs with yes
    · exact two_leaves (by omega) od yes localG
    · simpa only [add_zero] using MixedFibreLeafCensus.one_leaf localG (one_lt_fibre (by decide) pos)
  have disj : (D : Set ℕ).PairwiseDisjoint L := by
    intro i hi j hj ne
    have a := mem_of_mem_erase hi
    have b := mem_of_mem_erase hj
    exact (Fixed257CanonicalFibre.disjoint pr bal (divides i a) (divides j b)
      (coprime_fibres (by decide : 1<256) odd sf a b ne)).mono (filter_subset _ _) (filter_subset _ _)
  have sub : D.biUnion L ⊆ P.filter (fun p=>children P p=∅) := by
    intro p hp
    obtain ⟨d,_,mem⟩ := mem_biUnion.mp hp
    obtain ⟨inside,leaf⟩ := mem_filter.mp mem
    exact mem_filter.mpr ⟨(mem_filter.mp inside).1,leaf⟩
  have total := sum_le_sum costs
  rw [←card_biUnion disj,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,←card_filter] at total
  exact total.trans (card_le_card sub)

#print axioms original_leaf_count
end BinaryEvenRadicalFork
