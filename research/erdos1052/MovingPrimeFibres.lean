import MixedSevenUnion
import MixedNineteenExact

/-! No finite collection of odd-prime dyadic compositeness tests can
eliminate every prime-index fibre. The same exceptional prime indices
work for every natural source, and for arbitrarily many dyadic steps. -/
namespace FiniteDyadicTestBarrier
open Finset BinaryFibreFactorization MixedCyclotomicEleven
open private MixedCyclotomicEleven.expand_value MixedCyclotomicEleven.two from MixedCyclotomicValue

private theorem geometric {l : ℕ} (prime : l.Prime) (large : 2<l) (x : ℕ) :
    ((fibre x l:ℕ):ℤ)=∑i∈range l,(-(x:ℤ))^i := by
  have odd := prime.odd_of_ne_two (by omega)
  have fresh : ¬l∣2 := fun h=> (show l≠2 by omega) ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
  have h : fibre x l*(x+1)=x^l+1 := by
    calc
      fibre x l*(x+1)=value (2*l) x*(x+1) := rfl
      _=x^l+1 := by simpa only [MixedCyclotomicEleven.two] using MixedCyclotomicEleven.expand_value prime fresh x
  have H : ((fibre x l:ℕ):ℤ)*((x:ℤ)+1)=(x:ℤ)^l+1 := by exact_mod_cast h
  have S := geom_sum_mul (-(x:ℤ)) l
  rw [odd.neg_pow] at S
  apply mul_right_cancel₀ (show (x:ℤ)+1≠0 by positivity)
  linarith only [H,S]

theorem at_minus_one {p l x : ℕ} (index : l.Prime) (large : 2<l) (div : p∣x+1) :
    fibre x l≡l [MOD p] := by
  have zero : ((x+1:ℕ):ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at zero
  have base : -(x:ZMod p)=1 := by linear_combination -zero
  have h := congrArg (fun n : ℤ=>(n:ZMod p)) (geometric index large x)
  push_cast at h
  rw [base] at h
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] using h

private theorem periodic {p l : ℕ} (prime : p.Prime) (pos : 0<l)
    (cycle : l≡1 [MOD p-1]) (y : ZMod p) : y^l=y := by
  let : Fact p.Prime := ⟨prime⟩
  by_cases zero : y=0
  · simp [zero,pos.ne']
  obtain ⟨m,h⟩ := cycle.symm.dvd'
  have E : l=(p-1)*m+1 := by omega
  rw [E,pow_succ,pow_mul,ZMod.pow_card_sub_one_eq_one zero,one_pow,one_mul]

theorem flat {p l : ℕ} (prime : p.Prime) (index : l.Prime) (large : 2<l)
    (phase : l≡1 [MOD p*(p-1)]) (x : ℕ) : fibre x l≡1 [MOD p] := by
  let : Fact p.Prime := ⟨prime⟩
  have modp : l≡1 [MOD p] := phase.of_dvd (dvd_mul_right p (p-1))
  have cycle : l≡1 [MOD p-1] := phase.of_dvd (dvd_mul_left (p-1) p)
  let y : ZMod p := -(x:ZMod p)
  have sum : ((fibre x l:ℕ):ZMod p)=∑i∈range l,y^i := by
    have h := congrArg (fun n : ℤ=>(n:ZMod p)) (geometric index large x)
    push_cast at h
    exact h
  have val : ((fibre x l:ℕ):ZMod p)=1 := by
    rw [sum]
    by_cases eq : y=1
    · simp only [eq,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
      simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff l 1 p).mpr modp
    · apply mul_right_cancel₀ (sub_ne_zero.mpr eq)
      rw [geom_sum_mul,periodic prime index.pos cycle,one_mul]
  exact (ZMod.natCast_eq_natCast_iff _ 1 _).mp (by simpa only [Nat.cast_one] using val)

theorem unbounded (S : Finset ℕ) (pr : ∀p∈S,p.Prime ∧ p≠2) (B : ℕ) :
    ∃l : ℕ,l.Prime ∧ B<l ∧ 2<l ∧ ∀p∈S,∀x j : ℕ,¬p∣(fibre x l-1)+2^j := by
  classical
  let M := ∏p∈S,(p*(p-1))
  have mpos : 0<M := Finset.prod_pos (fun p hp=>by
    have h := (pr p hp).1.two_le
    exact Nat.mul_pos (by omega) (by omega))
  obtain ⟨l,index,big,rems⟩ := Nat.exists_prime_gt_modEq_one (max B 2) mpos.ne'
  have large : 2<l := lt_of_le_of_lt (le_max_right _ _) big
  refine ⟨l,index,lt_of_le_of_lt (le_max_left _ _) big,large,?_⟩
  intro p hp x j hit
  obtain ⟨prime,odd⟩ := pr p hp
  have fac : p*(p-1)∣M := Finset.dvd_prod_of_mem (fun t=>t*(t-1)) hp
  have fixed := (flat prime index large (rems.of_dvd fac) x).symm.dvd'
  have d : p∣2^j := (Nat.dvd_add_iff_right fixed).mpr hit
  exact odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow d))

#print axioms flat
#print axioms unbounded
end FiniteDyadicTestBarrier

/- An odd prime already supplied by the repeated source cannot reappear as
a child of another prime divisor of that same source. In prime-power
cyclotomic fibres the obstructing congruence is linear in the prime index. -/
namespace MovingSourceCollision
open Finset BinaryFibreFactorization UniqueFactorizationMonoid

theorem collision {a e p F : ℕ} {P : Finset ℕ} (pr : ∀r∈P,r.Prime ∧ r≠2 ∧ r≠257)
    (bal : (2^a+1)*(1+257^e)*(∏r∈P,(r+1))=2^(a+1)*257^e*(∏r∈P,r))
    (prime : p.Prime) (odd : p≠2) (other : p≠257) (fromSource : p∣1+257^e)
    (supplied : F∣1+257^e) (f2 : F≠2) (f257 : F≠257) (again : p∣F+1) : ¬F.Prime := by
  have hk : ∀w:ℕ,w.Prime → w∣257^e → w∈({257}:Finset ℕ) :=
    fun w hw hd=>mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hw (by norm_num : Nat.Prime 257)).mp (hw.dvd_of_dvd_pow hd))
  obtain ⟨_,_,_,_,_,_,root,free⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
      (fun r hr=>⟨(pr r hr).1,(pr r hr).2.1⟩) hk bal
  intro fp
  have member := root F fp f2 (by simpa using f257) supplied
  exact (free p prime odd (by simpa using other) fromSource F member) again

theorem power_flat {l p x j : ℕ} (prime : l.Prime) (large : 2<l) (div : p∣x+1) :
    fibre x (l^(j+1))≡l [MOD p] := by
  have od := prime.odd_of_ne_two (by omega)
  have pos : 0<l^(j+1) := pow_pos prime.pos _
  have hrad : radical (l^(j+1))=l := by
    simpa using radical_pow_of_prime prime.prime (n:=j+1) (Nat.succ_ne_zero j)
  have quot : l^(j+1)/l=l^j := by rw [pow_succ,Nat.mul_div_cancel _ prime.pos]
  have source : p∣x^(l^j)+1 := div.trans (by simpa only [one_pow] using (od.pow.nat_add_dvd_pow_add_pow x 1 : x+1∣x^(l^j)+1^(l^j)))
  rw [fibre_radical x pos,hrad,quot]
  exact FiniteDyadicTestBarrier.at_minus_one prime large source

theorem actual_power_composite {a k u l p j : ℕ} {P : Finset ℕ}
    (pr : ∀r∈P,r.Prime ∧ r≠2 ∧ r≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏r∈P,(r+1))=2^(a+1)*257^(2^k*u)*(∏r∈P,r))
    (hk : 3≤k) (hu : Odd u) (prime : l.Prime) (large : 2<l)
    (included : l^(j+1)∣u) (pp : p.Prime) (p2 : p≠2)
    (source : p∣257^(2^k)+1) (index : p∣l+1) : ¬(fibre (257^(2^k)) (l^(j+1))).Prime := by
  let x := (257:ℕ)^(2^k)
  let d := l^(j+1)
  have hb : 1<x := Nat.one_lt_pow (by positivity) (by decide)
  have dz : 257∣x := dvd_pow_self _ (by positivity)
  have pz : p≠257 := by intro eq; subst p; change 257∣x+1 at source; omega
  have d1 : 1<d := Nat.one_lt_pow (by omega) prime.one_lt
  have res := (OddFibreResidues.common hk d1 (Odd.of_dvd_nat hu included)).1
  have f2 : fibre x d≠2 := by change fibre x d%257=1 at res; omega
  have f257 : fibre x d≠257 := by change fibre x d%257=1 at res; omega
  have zero : u≠0 := by obtain ⟨v,h⟩:=hu; omega
  have eq : 1+257^(2^k*u)=x^u+1 := by rw [pow_mul,Nat.add_comm]
  have fd : fibre x d∣1+257^(2^k*u) := by
    rw [eq,product_fibres hb hu]
    exact dvd_prod_of_mem (fibre x) (Nat.mem_divisors.mpr ⟨included,zero⟩)
  have fromSource : p∣1+257^(2^k*u) := by
    rw [eq]
    exact source.trans (by simpa only [one_pow] using hu.nat_add_dvd_pow_add_pow x 1)
  have pair : fibre x d+1≡l+1 [MOD p] := (power_flat (j:=j) prime large source).add_right 1
  have again : p∣fibre x d+1 := Nat.dvd_of_mod_eq_zero
    ((show (fibre x d+1)%p=(l+1)%p from pair).trans (Nat.mod_eq_zero_of_dvd index))
  exact collision pr bal pp p2 pz fromSource fd f2 f257 again

private theorem composite_leaves {T : Finset ℕ} {A c : ℕ} (G : LargestChildForest.Forest T A c)
    (big : 1<A) (comp : ¬A.Prime) : 2≤(T.filter (fun p=>LargestChildForest.children T p=∅)).card := by
  classical
  let S := LargestChildForest.factors T A
  have prod : A=∏v∈S,v := G.root_product
  have nonempty : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,prod_empty] at prod
    omega
  have bound := RepeatedBaseElevenFork.roots_and_forks_le_leaves G
  change S.card+_≤_ at bound
  by_cases many : 1<S.card
  · omega
  have card : S.card=1 := by have h:=card_pos.mpr nonempty; omega
  obtain ⟨v,hv⟩ := card_eq_one.mp card
  have eq : A=v := by simpa [hv] using prod
  have member : v∈S := hv ▸ mem_singleton_self _
  exact False.elim (comp (eq ▸ (G.ordinary v (mem_filter.mp member).1).1))

def charged (k l : ℕ) : Prop := l%315≠1 ∨ ∃p : ℕ,p.Prime ∧ p≠2 ∧ p∣257^(2^k)+1 ∧ p∣l+1
noncomputable def chargedPrimes (k u : ℕ) : Finset ℕ := by
  classical
  exact u.primeFactors.filter (charged k)

theorem budget {a k u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 19≤k) (hu : Odd u) :
    u.divisors.card+1+(∑q∈chargedPrimes k u,u.factorization q)≤
      (P.filter (fun p=>LargestChildForest.children P p=∅)).card := by
  classical
  apply MixedFibreLeafCensus.sum_prime_powers pr bal seed (by omega) hu (filter_subset _ _)
  intro q hq i hi T c G
  obtain ⟨mem,move⟩ := mem_filter.mp hq
  obtain ⟨qp,dv,uz⟩ := Nat.mem_primeFactors.mp mem
  have odd : q≠2 := by intro eq; subst q; obtain ⟨t,ht⟩:=hu; omega
  rcases move with old|⟨p,pp,p2,source,index⟩
  · change LargestChildForest.Forest T (MixedCyclotomicEleven.value (2*q^(i+1)) (257^(2^k))) c at G
    rw [pow_succ',←Nat.mul_assoc] at G
    exact PrimePower315Leaves.two_leaves i G qp odd hk old
  · have big : 2<q := by have := qp.two_le; omega
    have fd := (qp.pow_dvd_iff_le_factorization uz).mpr hi
    have comp := actual_power_composite pr bal (by omega) hu qp big fd pp p2 source index
    have hb : 1<(257:ℕ)^(2^k) := Nat.one_lt_pow (by positivity) (by decide)
    exact composite_leaves G (one_lt_fibre hb (pow_pos qp.pos _)) comp

#print axioms budget
#print axioms collision
#print axioms power_flat
#print axioms actual_power_composite
end MovingSourceCollision
