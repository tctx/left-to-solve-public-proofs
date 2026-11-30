import RepeatedAnyRootWitness
import Mathlib.NumberTheory.Multiplicity

/-! Physical constraints on root terminality, support cardinality, and cross-source charge in a repeated 257 divisor family. -/

namespace RepeatedTerminalCap
open Finset LargestChildForest

private theorem alignment {c k t : ℕ} (hk : 9≤k) (pos : c≠0)
    (form : 257^c=2^k*t+1) : 2^(k-8)∣c := by
  have cong : (257:ℕ)^c≡1 [MOD 2^k] := by rw [form];simp [Nat.ModEq,Nat.add_mod]
  have even : Even c := by
    by_contra wrong
    obtain ⟨v,hv⟩ := Nat.not_even_iff_odd.mp wrong
    have lo := cong.of_dvd (show 512∣2^k from pow_dvd_pow 2 hk)
    have alt : (257:ℕ)^c≡257 [MOD 512] := by
      rw [hv,pow_succ,pow_mul]
      have h := ((by decide : (257:ℕ)^2≡1 [MOD 512]).pow v).mul_right 257
      simpa only [one_pow,one_mul] using h
    exact (by decide : ¬(257:ℕ)≡1 [MOD 512]) (alt.symm.trans lo)
  have lte := padicValNat.pow_two_sub_one (by decide : 1<257) (by decide) pos even
  rw [show padicValNat 2 (257+1)=1 by decide +kernel,
      show padicValNat 2 (257-1)=8 by decide +kernel] at lte
  have ge := Nat.one_lt_pow pos (by decide : 1<257)
  have high := (padicValNat_dvd_iff_le (by omega : 257^c-1≠0)).mp cong.symm.dvd'
  exact (padicValNat_dvd_iff_le pos).mpr (by omega)

theorem terminal_divisor {p k d c : ℕ} (hk : 9≤k) (pp : p.Prime) (p2 : p≠2)
    (src : p∣257^(2^k*d)+1) (leaf : p+1=2*257^c) :
    2^(k-8)∣c ∧ p∣2^(512*d)-1 := by
  have hs : p∣(257^d)^(2^k)+1 := by rwa [←pow_mul,Nat.mul_comm d]
  obtain ⟨v,eq⟩ := Nat.pow_pow_add_primeFactors_one_lt pp p2 hs
  have form : 257^c=2^k*v+1 := by rw [pow_succ] at eq; nlinarith only [eq,leaf]
  have cpos : c≠0 := by intro h;rw [h,pow_zero,mul_one] at leaf;have := pp.two_le;omega
  have align := alignment hk cpos form
  refine ⟨align,?_⟩
  obtain ⟨t,ct⟩ := align
  let B := 2^(k-8)
  let X : ZMod p := 257^B
  have kb : 2^k=B*256 := by
    change 2^k=2^(k-8)*2^8
    rw [←pow_add,show k-8+8=k by omega]
  have neg : X^(256*d)= -1 := by
    change ((257:ZMod p)^B)^(256*d)= -1
    rw [←pow_mul,←Nat.mul_assoc,←kb,eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr src
  have periodic : X^(512*d)=1 := by
    rw [show 512*d=(256*d)*2 by omega,pow_mul,neg,neg_one_sq]
  have unit : (2:ZMod p)*X^t=1 := by
    have h := congrArg (fun z : ℕ=>(z:ZMod p)) leaf.symm
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add,Nat.cast_one,ZMod.natCast_self,zero_add] at h
    change (2:ZMod p)*((257:ZMod p)^B)^t=1
    rwa [←pow_mul,←ct]
  have vanish : (X^t)^(512*d)=1 := by
    calc
      _=(X^(512*d))^t := by rw [←pow_mul X t (512*d),←pow_mul X (512*d) t,Nat.mul_comm t (512*d)]
      _=1 := by rw [periodic,one_pow]
  have two : (2:ZMod p)^(512*d)=1 := by
    have h := congrArg (fun z : ZMod p=>z^(512*d)) unit
    simpa only [mul_pow,vanish,mul_one,one_pow] using h
  have fin : (2:ℕ)^(512*d)≡1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ 1 _).mp (by simpa using two)
  exact fin.symm.dvd'

theorem not_terminal_small_label {p k d c : ℕ} (hk : 14≤k) (dp : 0<d) (small : d≤2^(k-14))
    (pp : p.Prime) (p2 : p≠2) (src : p∣257^(2^k*d)+1) : p+1≠2*257^c := by
  intro leaf
  obtain ⟨charge,dvd⟩ := terminal_divisor (by omega) pp p2 src leaf
  have cp : 0<c := by
    by_contra! wrong
    rw [show c=0 by omega,pow_zero,mul_one] at leaf
    have := pp.two_le
    omega
  have minc := Nat.le_of_dvd cp charge
  have powers : 2^(k-8)=(2:ℕ)^6*2^(k-14) := by rw [←pow_add,show 6+(k-14)=k-8 by omega]
  rw [powers] at minc
  have lo := Nat.pow_le_pow_right (by decide : 0<2) (show 512*d≤8*c by norm_num1 at minc; omega)
  rw [pow_mul 2 8 c] at lo
  have base := Nat.pow_le_pow_left (by decide : 2^8≤257) c
  have nz : 1<(2:ℕ)^(512*d) := Nat.one_lt_pow (by positivity) (by decide)
  have upper := Nat.le_of_dvd (by omega : 0<2^(512*d)-1) dvd
  omega

theorem not_terminal_base {p k c : ℕ} (hk : 14≤k) (pp : p.Prime) (p2 : p≠2)
    (src : p∣257^(2^k)+1) : p+1≠2*257^c :=
  not_terminal_small_label (d:=1) hk (by decide) (Nat.one_le_pow _ _ (by decide)) pp p2 (by simpa using src)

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

theorem base_root_nonterminal {P : Finset ℕ} {B E p k : ℕ} (G : Forest P B E) (hk : 14≤k)
    (mem : p∈P) (src : p∣257^(2^k)+1) : (children P p).Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro empty
  have ord := G.ordinary p mem
  exact not_terminal_base hk ord.1 ord.2.1 src (terminal_form (k:=k) (d:=1) G (by omega) mem empty (by simpa using src))

open private RepeatedNonleafRoots.product_dvd from RepeatedNonleafRoots

theorem nonleaf {P : Finset ℕ} {B E F k d : ℕ} (G : Forest P B E) (hk : 9≤k) (hd : 0<d)
    (sf : Squarefree F) (included : F∣257^(2^k*d)+1) (members : ∀p∈F.primeFactors,p∈P)
    (large : 2^(512*d)-1<F) :
    ∃p∈F.primeFactors,p∈P ∧ 2^(k+1)<p ∧ (children P p).Nonempty := by
  classical
  by_contra! none
  have all (p : ℕ) (hp : p∈F.primeFactors) : p∣2^(512*d)-1 := by
    have mem := members p hp
    have pp := G.ordinary p mem
    have src := (Nat.dvd_of_mem_primeFactors hp).trans included
    have high := (RepeatedNonleafRoots.root_size pp.1 pp.2.1 src).1
    exact (terminal_divisor hk pp.1 pp.2.1 src (terminal_form G (by omega) mem (none p hp mem high) src)).2
  have total := RepeatedNonleafRoots.product_dvd (fun p hp=>(Nat.mem_primeFactors.mp hp).1) all
  rw [Nat.prod_primeFactors_of_squarefree sf] at total
  have pos : 1<(2:ℕ)^(512*d) := Nat.one_lt_pow (by positivity) (by decide)
  exact large.not_ge (Nat.le_of_dvd (by omega) total)

#print axioms nonleaf
#print axioms base_root_nonterminal
#print axioms terminal_divisor
#print axioms not_terminal_small_label
#print axioms not_terminal_base
end RepeatedTerminalCap

namespace RepeatedThreeVertices
open Finset BinaryFibreFactorization LargestChildForest

private theorem shift {p q c : ℕ} (P : Finset ℕ) {F : ℕ} (G : Forest P F c)
    (hp : p∈P) (res : p%4=1) (modp : p%257=1) (support : ∏r∈children P p,r=q) :
    p+1=2*q := by
  have a : 1 ≤ (p+1).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp (by omega)
  have b : ¬ 2≤(p+1).factorization 2 := by
    intro h
    have dvd := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _) (k:=2)).mpr h
    change 4∣p+1 at dvd; omega
  have z : (p+1).factorization 257=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    omega
  simpa only [support,z,pow_zero,mul_one,show (p+1).factorization 2=1 by omega,pow_one]
    using G.shift_product p hp

theorem local_count {k d c : ℕ} {T : Finset ℕ} (hk : 3≤k) (odd : Odd d) (hd : 1<d)
    (G : Forest T (fibre (257^(2^k)) d) c) : 3≤T.card := by
  classical
  let F := fibre (257^(2^k)) d
  obtain ⟨p,hp,big,q,hq⟩ := RepeatedAnyRootWitness.nonterminal (by omega : 1≤k) G odd hd
  have pm := (mem_filter.mp hp).1
  have qm := (mem_filter.mp hq).1
  have qdvd := (mem_filter.mp hq).2
  have neq : p≠q := by
    rintro rfl
    exact (G.ordinary p pm).1.not_dvd_one ((Nat.dvd_add_right dvd_rfl).mp qdvd)
  by_contra! small
  have sub : ({p,q}:Finset ℕ)⊆T := by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro pm qm
  have all := eq_of_subset_of_card_le sub (by simpa [neq] using (show T.card≤2 by omega))
  have cases {r : ℕ} (mem : r∈T) : r=p ∨ r=q := by simpa [←all] using mem
  have roots : factors T F={p} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨hp,?_⟩
    intro r hr
    exact (cases (mem_filter.mp hr).1).resolve_right (fun eq => G.root_free r hr p pm (by simpa only [eq] using qdvd))
  have same : F=p := by simpa only [roots,prod_singleton] using (show F=∏v∈factors T F,v from G.root_product)
  have cs : children T p={q} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨hq,?_⟩
    intro r hr
    exact (cases (mem_filter.mp hr).1).resolve_left (fun eq => G.root_free p hp p pm (eq ▸ (mem_filter.mp hr).2))
  have endq : children T q=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro r hr
    rcases cases (mem_filter.mp hr).1 with eq|eq
    · exact G.root_free p hp q qm (eq ▸ (mem_filter.mp hr).2)
    · have dv : q∣q+1 := eq ▸ (mem_filter.mp hr).2
      exact (G.ordinary q qm).1.not_dvd_one ((Nat.dvd_add_right dvd_rfl).mp dv)
  obtain ⟨z,r2⟩ := OddFibreResidues.common hk hd odd
  change F%257=1 at z
  change 2048∣F-1 at r2
  rw [same] at z r2
  have pos := (G.ordinary p pm).1.two_le
  have h8 : p≡1 [MOD 8] :=
    ((Nat.modEq_iff_dvd' (by clear * - pos;omega : 1≤p)).mpr ((by decide : 8∣2048).trans r2)).symm
  have pq := shift T G (q:=q) pm (h8.of_dvd (by decide : 4∣8)) z (by simp [cs])
  have qz : q%257=1 := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 257 2=1)
    (show 2*q≡2*1 [MOD 257] from pq ▸ (show p≡1 [MOD 257] from z).add_right 1)
  have qf : q%4=1 := Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ)≠0)
    (show 2*q≡2*1 [MOD 2*4] from pq ▸ h8.add_right 1)
  have last := shift T G qm qf qz (q:=1) (by simp [endq])
  have qp := (G.ordinary q qm).1.two_le
  clear * - last qp
  omega
#print axioms local_count
open private RepeatedAbsoluteCensus.terminal_form from RepeatedDivisorCostBundle

/-- The exceptional halved base fibre already has two leaves and an ordinary internal vertex. -/
theorem base_count {k A c : ℕ} {T : Finset ℕ} (hk : 1≤k) (seed : 2*A=257^(2^k)+1)
    (G : Forest T A c) : 3≤T.card := by
  classical
  have leaves := RepeatedBaseElevenFork.two_leaves G hk seed
  by_contra! small
  have sub : (T.filter (fun p=>children T p=∅))⊆T := filter_subset _ _
  have all := eq_of_subset_of_card_le sub (by omega)
  have residue (p : ℕ) (hp : p∈factors T A) : (p:ZMod 257) = -1 := by
    obtain ⟨mem,dv⟩ := mem_filter.mp hp
    have empty := (mem_filter.mp (show p∈T.filter (fun p=>children T p=∅) by rw [all];exact mem)).2
    have inc : p∣257^(2^k*1)+1 := by rw [mul_one,←seed];exact dvd_mul_of_dvd_right dv 2
    have form := RepeatedAbsoluteCensus.terminal_form G hk mem empty inc
    have pos : (p+1).factorization 257≠0 := by
      intro z
      rw [z,pow_zero,mul_one] at form
      have := (G.ordinary p mem).1.two_le
      omega
    have cast := congrArg (Nat.castRingHom (ZMod 257)) form
    change (↑(p+1:ℕ):ZMod 257) = ↑(2*257^((p+1).factorization 257):ℕ) at cast
    push_cast at cast
    rw [show (257:ZMod 257)=0 by decide,zero_pow pos,mul_zero] at cast
    linear_combination cast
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
#print axioms base_count
open MixedFibreLeafCensus RepeatedSource257

theorem original {a k u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 3≤k) (hu : Odd u) :
    3*u.divisors.card≤P.card := by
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
  have cost (d : ℕ) (hd : d∈u.divisors) : 3≤(T d).card := by
    by_cases d1 : d=1
    · subst d
      have G := RepeatedDivisorForest.actual pr bal he seed (divs 1 hd)
        (by simpa [src,b] using baseOdd) (by simpa [src,b] using baseZ)
        (by simpa [src,b] using baseLarge)
      exact base_count (k:=k) (by omega) (by simpa only [src,b,if_pos rfl,ite_true] using baseEq) G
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
    exact local_count hk od (by have := Nat.pos_of_mem_divisors hd;omega)
      (by simpa only [T,src,if_neg d1,b] using G)
  have inside : u.divisors.biUnion T⊆P := by
    intro p h
    obtain ⟨d,_,mem⟩ := mem_biUnion.mp h
    exact (mem_filter.mp mem).1
  have total := sum_le_sum cost
  rw [←card_biUnion disj] at total
  have bound := total.trans (card_le_card inside)
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm u.divisors.card] using bound
#print axioms original
end RepeatedThreeVertices

namespace RepeatedCrossSourceCharge
open Finset LargestChildForest RepeatedSource257 BinaryFibreFactorization MixedFibreLeafCensus

theorem budget {a k u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 6≤k) (hu : Odd u) (ha : 40≤a)
    (reject : ¬HasLayerTenWindow P) : 1025*u.divisors.card ≤ 1+∑p∈P\(u.divisors.biUnion (fun d=>descendants P (src (257^(2^k)) d))),(p+1).factorization 257 := by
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
  have localCost (d : ℕ) (hd : d∈u.divisors) : 1025+C d ≤ 2^k*d.totient := by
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
      have h := (RepeatedIndexWindowCost.cost ha e40 pr bal sub closed tiny units eq reject).1
      simp only [Nat.totient_one,mul_one]
      omega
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
    have win := (RepeatedIndexWindowCost.cost ha e40 pr bal sub closed tiny units eq reject).1
    omega
  have total := Finset.sum_le_sum localCost
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←Finset.mul_sum,Nat.sum_totient] at total
  have combined : (∑d∈u.divisors,C d)=∑p∈u.divisors.biUnion T,(p+1).factorization 257 := by
    rw [sum_biUnion disj]
  have subset : u.divisors.biUnion T⊆P := by
    intro p h
    obtain ⟨d,_,mem⟩ := mem_biUnion.mp h
    exact (mem_filter.mp mem).1
  have split := Finset.sum_sdiff subset (f:=fun p:ℕ=>(p+1).factorization 257)
  have charge := Fixed257CanonicalFibre.all_charge pr bal he seed
  rw [←split,←combined] at charge
  change 1025*u.divisors.card≤1+∑p∈P\u.divisors.biUnion T,(p+1).factorization 257
  simp only [Nat.cast_id,Nat.mul_comm u.divisors.card] at total
  omega
#print axioms budget
end RepeatedCrossSourceCharge
