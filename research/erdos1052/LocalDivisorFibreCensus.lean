import MixedPhaseUniform
import DivisorFibreLeafCensus

/-! A callback for arbitrary local proofs and a global count that sums all
prime-power labels supplied by selected primes, including multiplicities. -/
namespace MixedFibreLeafCensus
open Finset LargestChildForest RepeatedSource257 BinaryFibreFactorization

theorem of_local {a k u : ℕ} {P D : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 1≤k) (hu : Odd u)
    (sub : D⊆u.divisors) (nobase : 1∉D)
    (good : ∀d∈D,∀(T : Finset ℕ) (c : ℕ), Forest T (fibre (257^(2^k)) d) c →
      2≤(T.filter (fun p=>children T p=∅)).card) :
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
    · have forced := good d used (descendants P (src b d)) _ (by
        simpa only [src,if_neg d1,b] using G)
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

#print axioms of_local

private def powers (u q : ℕ) : Finset ℕ := (range (u.factorization q)).image (fun i=>q^(i+1))

theorem sum_prime_powers {a k u : ℕ} {P Q : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 1≤k) (hu : Odd u) (sub : Q⊆u.primeFactors)
    (good : ∀q∈Q,∀i<u.factorization q,∀(T : Finset ℕ) (c : ℕ),
      Forest T (fibre (257^(2^k)) (q^(i+1))) c → 2≤(T.filter (fun p=>children T p=∅)).card) :
    u.divisors.card+1+(∑q∈Q,u.factorization q)≤(P.filter (fun p=>children P p=∅)).card := by
  classical
  have prime {q : ℕ} (hq : q∈Q) := (Nat.mem_primeFactors.mp (sub hq)).1
  have hu0 : u≠0 := by obtain ⟨x,hx⟩:=hu; omega
  let D := Q.biUnion (powers u)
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
  have blocks : (Q:Set ℕ).PairwiseDisjoint (powers u) := by
    intro q hq r hr ne
    apply disjoint_left.mpr
    intro d h1 h2
    obtain ⟨i,_,di⟩ := mem_image.mp h1
    obtain ⟨j,_,dj⟩ := mem_image.mp h2
    have div : q∣r^(j+1) := by rw [dj,←di]; exact dvd_pow_self _ (by omega)
    exact ne ((Nat.prime_dvd_prime_iff_eq (prime hq) (prime hr)).mp ((prime hq).dvd_of_dvd_pow div))
  have card : D.card=∑q∈Q,u.factorization q := by
    rw [show D=Q.biUnion (powers u) from rfl,card_biUnion blocks]
    apply sum_congr rfl
    intro q hq
    have inj : Function.Injective (fun i : ℕ=>q^(i+1)) := by
      intro i j eq
      have h := Nat.pow_right_injective (prime hq).two_le eq
      omega
    simp only [powers,card_image_of_injective _ inj,card_range]
  have total := of_local pr bal seed hk hu covered nonbase (by
    intro d hd T c G
    obtain ⟨q,hq,i,hi,rfl⟩ := form hd
    exact good q hq i hi T c G)
  simpa only [card] using total

#print axioms sum_prime_powers
end MixedFibreLeafCensus
