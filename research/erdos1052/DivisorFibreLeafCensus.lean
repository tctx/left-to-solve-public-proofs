import PrimePowerSourceLeaves
import RepeatedSourceDisjoint
import BinaryFibreFactorization

/-! An ordinary leaf for every cyclotomic divisor label, and a second leaf
for the base and every label satisfying the residue obstruction. -/
namespace MixedFibreLeafCensus
open Finset LargestChildForest RepeatedSource257 BinaryFibreFactorization

theorem two_of_residues {P : Finset ℕ} {A e : ℕ} (G : Forest P A e)
    (cut : A%11≠1) (res : A%257=1) (modulus : 2048∣A-1) :
    2 ≤ (P.filter (fun p=>children P p=∅)).card := by
  classical
  let S := factors P A
  have prod : A=∏v∈S,v := G.root_product
  have nonempty : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,prod_empty] at prod
    exact cut (by rw [prod]; decide)
  have bound := RepeatedBaseElevenFork.roots_and_forks_le_leaves G
  change S.card+_≤_ at bound
  by_cases many : 1<S.card
  · omega
  have one : S.card=1 := by have := card_pos.mpr nonempty; omega
  obtain ⟨w,hw⟩ := card_eq_one.mp one
  have aw : A=w := by simpa [hw] using prod
  have root : A∈P := by
    have mem : w∈S := hw ▸ mem_singleton_self _
    exact aw ▸ (mem_filter.mp mem).1
  obtain ⟨x,h,_,_,vis,_,p,hp,r,hr,pd,rd,lt⟩ := PrimePowerElevenForest.forced_fork G root cut res modulus
  have fork : 1<(children P (x h)).card := one_lt_card.mpr
    ⟨p,mem_filter.mpr ⟨hp,pd⟩,r,mem_filter.mpr ⟨hr,rd⟩,lt.ne⟩
  have positive : 0<(P.filter (fun p=>1<(children P p).card)).card := card_pos.mpr
    ⟨x h,mem_filter.mpr ⟨vis h le_rfl,fork⟩⟩
  omega


noncomputable def src (b d : ℕ) := if d=1 then (b+1)/2 else fibre b d

theorem src_dvd {b d : ℕ} (hb : 1<b) (even : 2∣b+1) : src b d ∣ fibre b d := by
  by_cases hd : d=1
  · subst d
    rw [src,if_pos rfl,fibre_one hb]
    exact ⟨2,(Nat.div_mul_cancel even).symm⟩
  · simp [src,hd]

theorem source_squarefree {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (he : 0<e) : Squarefree (257^e+1) := by
  obtain ⟨eq,large,odd,nz,divide⟩ := base_source (t:=e) he (show Odd 1 by decide)
  have sf := (ordinary_source pr bal (by simpa using divide) odd nz large).1
  rw [←eq]
  exact (Nat.squarefree_mul (Nat.prime_two.coprime_iff_not_dvd.mpr odd)).mpr
    ⟨Nat.squarefree_two,sf⟩

theorem one_leaf {P : Finset ℕ} {A e : ℕ} (G : Forest P A e) (large : 1<A) :
    1≤(P.filter (fun p=>children P p=∅)).card := by
  have root : (factors P A).Nonempty := by
    by_contra hn
    have eq := G.root_product
    rw [not_nonempty_iff_eq_empty.mp hn,prod_empty] at eq
    omega
  have h := RepeatedBaseElevenFork.roots_and_forks_le_leaves G
  have := card_pos.mpr root
  omega

/-- The selected set may contain labels of any shape. A second leaf is
counted for each selected nonbase label; the base always supplies two. -/
theorem census {a k u : ℕ} {P D : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 1≤k) (hu : Odd u)
    (sub : D⊆u.divisors) (nobase : 1∉D)
    (good : ∀d∈D,
      let F := fibre (257^(2^k)) d
      F%11≠1 ∧ F%257=1 ∧ 2048∣F-1) :
    u.divisors.card+1+D.card ≤ (P.filter (fun p=>children P p=∅)).card := by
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
  let L := fun d =>
    let T := descendants P (src b d)
    (T.filter fun p=>children T p=∅).card
  have localBound (d : ℕ) (hd : d∈u.divisors) :
      1+(if d∈insert 1 D then 1 else 0) ≤ L d := by
    by_cases d1 : d=1
    · subst d
      have G := RepeatedDivisorForest.actual pr bal he seed (divs 1 hd)
        (by simpa [src,b] using baseOdd) (by simpa [src,b] using baseZ)
        (by simpa [src,b] using baseLarge)
      simpa only [mem_insert_self,if_true] using
        RepeatedBaseElevenFork.two_leaves G hk (by simpa [src,b] using baseEq)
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
    by_cases used : d∈D
    · obtain ⟨cut,res,modulus⟩ := good d used
      have forced := two_of_residues G (by simpa [src,d1] using cut)
        (by simpa [src,d1] using res) (by simpa [src,d1] using modulus)
      simpa [d1,used,L] using forced
    · simpa [d1,used,L] using one_leaf G low
  have total := RepeatedSourceDisjoint.leaf_budget u.divisors (src b) pr bal divs cop
  change (∑d∈u.divisors,L d) ≤ _ at total
  have count := (sum_le_sum localBound).trans total
  have subset : insert 1 D ⊆ u.divisors := insert_subset baseMem sub
  have filterEq : u.divisors.filter (·∈insert 1 D)=insert 1 D := by
    ext d
    simp only [mem_filter]
    exact ⟨And.right,fun h=>⟨subset h,h⟩⟩
  rw [sum_add_distrib,←Finset.card_filter,filterEq,card_insert_of_notMem nobase] at count
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using count

#print axioms census
end MixedFibreLeafCensus

/- Every nonbase divisor fibre, regardless of its prime factors, has the
two residues required for the dyadic part of the forest fork. -/
namespace OddFibreResidues
open Polynomial BinaryFibreFactorization

private theorem cast_fibre (b d m : ℕ) (hb : 1≤b) :
    ((fibre b d : ℕ):ZMod m)=(cyclotomic (2*d) (ZMod m)).eval (b:ZMod m) := by
  have value := cyclotomic.eval_apply (b:ℤ) (2*d) (Int.castRingHom (ZMod m))
  simp only [Int.coe_castRingHom,Int.cast_natCast] at value
  have nn := cyclotomic_nonneg (2*d) (by exact_mod_cast hb : (1:ℤ)≤b)
  rw [fibre,←Int.cast_natCast,Int.natAbs_of_nonneg nn,←value]

private theorem not_power {d p : ℕ} (hd : 1<d) (odd : Odd d) (pr : p.Prime)
    (k : ℕ) : p^k≠2*d := by
  intro eq
  have twoDiv : 2∣p^k := eq ▸ dvd_mul_right 2 d
  have ep := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp
    (Nat.prime_two.dvd_of_dvd_pow twoDiv)
  subst p
  obtain ⟨r,rr,rd⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  have rpower : r∣2^k := eq ▸ rd.trans (dvd_mul_left d 2)
  have r2 := (Nat.prime_dvd_prime_iff_eq rr Nat.prime_two).mp (rr.dvd_of_dvd_pow rpower)
  subst r
  obtain ⟨t,ht⟩ := odd
  omega

theorem common {k d : ℕ} (hk : 3≤k) (hd : 1<d) (odd : Odd d) :
    let F := fibre (257^(2^k)) d
    F%257=1 ∧ 2048∣F-1 := by
  let b := (257:ℕ)^(2^k)
  have hb : 1<b := Nat.one_lt_pow (by positivity) (by decide)
  have dz : 257∣b := dvd_pow_self _ (by positivity)
  have bz : (b:ZMod 257)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr dz
  have fz : ((fibre b d:ℕ):ZMod 257)=1 := by
    rw [cast_fibre _ _ _ hb.le,bz,←coeff_zero_eq_eval_zero,cyclotomic_coeff_zero _ (by omega)]
  have base : b ≡ 1 [MOD 2048] := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hk
    have h : (257:ℕ)^(2^3) ≡ 1 [MOD 2048] := by decide
    simpa only [b,hi,pow_add,pow_mul,one_pow] using h.pow (2^i)
  have bd : (b:ZMod 2048)=1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr base
  have fd : ((fibre b d:ℕ):ZMod 2048)=1 := by
    rw [cast_fibre _ _ _ hb.le,bd,eval_one_cyclotomic_not_prime_pow (not_power hd odd)]
  have one : fibre b d ≡ 1 [MOD 2048] := (ZMod.natCast_eq_natCast_iff _ _ _).mp fd
  change fibre b d%2048=1%2048 at one
  change fibre b d%257=1 ∧ 2048∣fibre b d-1
  exact ⟨(ZMod.natCast_eq_natCast_iff _ _ _).mp fz,by omega⟩

#print axioms common
end OddFibreResidues

namespace MixedPrimePowerLeafBudget
open Finset BinaryFibreFactorization LargestChildForest

/-- Every nonbase divisor label with nonidentity residue contributes a
second leaf. This also covers labels beyond the explicit tower family. -/
theorem of_mod_eleven {a k u : ℕ} {P D : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 3≤k) (hu : Odd u)
    (sub : D⊆u.divisors) (nobase : 1∉D) (move : ∀d∈D,fibre (257^(2^k)) d%11≠1) :
    u.divisors.card+1+D.card ≤ (P.filter (fun p=>children P p=∅)).card := by
  apply MixedFibreLeafCensus.census pr bal seed (by omega) hu sub nobase
  intro d hd
  have positive := Nat.pos_of_mem_divisors (sub hd)
  have notone : d≠1 := fun eq=>nobase (eq ▸ hd)
  exact ⟨move d hd,OddFibreResidues.common hk (by omega)
    (Odd.of_dvd_nat hu (Nat.dvd_of_mem_divisors (sub hd)))⟩

#print axioms of_mod_eleven
end MixedPrimePowerLeafBudget

/- Distinct pairs b,q*b can supply a second leaf at either endpoint. -/
namespace PairedFibreLeafBudget
open Finset BinaryFibreFactorization LargestChildForest

theorem bound {a k q v : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*(q*v)))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*(q*v))*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 3≤k) (odd : Odd (q*v))
    (qbig : 1<q) (fresh : ¬q∣v)
    (pairs : ∀b∈v.divisors,
      (b≠1 ∧ fibre (257^(2^k)) b%11≠1) ∨ fibre (257^(2^k)) (q*b)%11≠1) :
    (q*v).divisors.card+1+v.divisors.card ≤ (P.filter (fun p=>children P p=∅)).card := by
  classical
  let good := fun b=>b≠1 ∧ fibre (257^(2^k)) b%11≠1
  let pick := fun b=>if good b then b else q*b
  let D := v.divisors.image pick
  have facts (b : ℕ) (hb : b∈v.divisors) : pick b∈(q*v).divisors ∧ good (pick b) := by
    have dv := Nat.dvd_of_mem_divisors hb
    have bp := Nat.pos_of_mem_divisors hb
    have v0 := (Nat.mem_divisors.mp hb).2
    have q0 : q≠0 := by omega
    by_cases h : good b
    · simp only [pick,if_pos h]
      exact ⟨Nat.mem_divisors.mpr ⟨dv.trans (dvd_mul_left v q),mul_ne_zero q0 v0⟩,h⟩
    · simp only [pick,if_neg h]
      have neq : q*b≠1 := by
        intro e
        have qa := dvd_mul_right q b
        rw [e] at qa
        exact (by omega : q≠1) (Nat.dvd_one.mp qa)
      exact ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left q dv,mul_ne_zero q0 v0⟩,
        neq,(pairs b hb).resolve_left h⟩
  have inject : Set.InjOn pick (v.divisors : Set ℕ) := by
    intro b hb c hc eq
    by_cases left : good b <;> by_cases right : good c
    · simpa only [pick,if_pos left,if_pos right] using eq
    · simp only [pick,if_pos left,if_neg right] at eq
      exact False.elim (fresh ((show q∣b from ⟨c,eq⟩).trans (Nat.dvd_of_mem_divisors hb)))
    · simp only [pick,if_neg left,if_pos right] at eq
      exact False.elim (fresh ((show q∣c from ⟨b,eq.symm⟩).trans (Nat.dvd_of_mem_divisors hc)))
    · simp only [pick,if_neg left,if_neg right] at eq
      exact Nat.eq_of_mul_eq_mul_left (by omega) eq
  have imageFacts (d : ℕ) (hd : d∈D) : d∈(q*v).divisors ∧ good d := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
    exact facts b hb
  have bound := MixedPrimePowerLeafBudget.of_mod_eleven pr bal seed hk odd
    (D:=D) (fun d hd=>(imageFacts d hd).1) (fun h=>(imageFacts 1 h).2.1 rfl)
    (fun d h=>(imageFacts d h).2.2)
  simpa only [D,card_image_of_injOn inject] using bound

#print axioms bound
end PairedFibreLeafBudget
