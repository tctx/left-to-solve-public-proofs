import GreedyOfficialH1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.LinearCombination

namespace GreedySourceOrder

/-- Every ordinary prime over a prime index has exact binary order 16 times
that index. This applies to every factor, including nonmaximal ones. -/
theorem exact_order {l r : ℕ} (hl : l.Prime) (hr : r.Prime)
    (r2 : r≠2) (r257 : r≠257) (div : r∣256^l+1) :
    orderOf (2:ZMod r)=16*l ∧ 16*l∣r-1 := by
  letI : Fact r.Prime := ⟨hr⟩
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at z
  have e256 : (2:ZMod r)^8=256 := by norm_num
  have minus : (2:ZMod r)^(8*l)= -1 := by
    rw [pow_mul,e256]
    exact eq_neg_of_add_eq_zero_left z
  have minus_ne : (-1:ZMod r) ≠ 1 := by
    intro eq
    apply r2
    apply (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    change (2:ZMod r)=0
    linear_combination -eq
  have period : (2:ZMod r)^(16*l)=1 := by
    rw [show 16*l=(8*l)*2 by omega,pow_mul,minus]
    norm_num
  have order : orderOf (2:ZMod r)=16*l := by
    apply orderOf_eq_of_pow_and_pow_div_prime (Nat.mul_pos (by decide) hl.pos) period
    intro p hp dp
    rcases hp.dvd_mul.mp dp with h2|hL
    · have dpow : p∣2^4 := h2
      have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow dpow)
      subst p
      rw [show 16*l/2=8*l by omega,minus]
      exact minus_ne
    · have peq := (Nat.prime_dvd_prime_iff_eq hp hl).mp hL
      rw [peq,Nat.mul_div_cancel _ hl.pos]
      intro eq
      have sq : ((2:ZMod r)^8)^2=1 := by simpa only [←pow_mul] using eq
      rcases sq_eq_one_iff.mp sq with pos|neg
      · have pow : (2:ZMod r)^(8*l)=1 := by rw [pow_mul,pos,one_pow]
        exact minus_ne (minus.symm.trans pow)
      · apply r257
        apply (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 257)).mp
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        change (257:ZMod r)=0
        rw [e256] at neg
        linear_combination neg
  refine ⟨order,?_⟩
  rw [←order]
  apply orderOf_dvd_of_pow_eq_one
  apply ZMod.pow_card_sub_one_eq_one
  intro eq
  rw [eq,zero_pow (Nat.mul_pos (by decide : 0<16) hl.pos).ne'] at period
  exact zero_ne_one period

/-- As 2 is a quadratic residue at such a root, the full prime congruence
is actually 1 modulo 32 times the index. -/
theorem root_congruence {l r : ℕ} (hl : l.Prime) (hr : r.Prime)
    (r2 : r≠2) (r257 : r≠257) (div : r∣256^l+1) : 32*l∣r-1 := by
  letI : Fact r.Prime := ⟨hr⟩
  obtain ⟨ord,d⟩ := exact_order hl hr r2 r257 div
  have dv8 : 8∣r-1 := (show 8∣16*l from ⟨2*l, by omega⟩).trans d
  have residue : r%8=1 := by have := hr.two_le; omega
  obtain ⟨x,hx⟩ := (ZMod.exists_sq_eq_two_iff r2).mpr (Or.inl residue)
  have xn : x≠0 := by
    intro zero
    rw [zero,zero_mul] at hx
    apply r2
    exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp hx)
  have half := ZMod.pow_card_sub_one_eq_one xn
  have eq : (2:ZMod r)^((r-1)/2)=1 := by
    rw [hx,←sq x,←pow_mul]
    rwa [show 2*((r-1)/2)=r-1 by omega]
  have divides := orderOf_dvd_of_pow_eq_one eq
  rw [ord] at divides
  obtain ⟨k,hk⟩ := divides
  refine ⟨k,?_⟩
  calc
    r-1=2*((r-1)/2) := by omega
    _ = 2*(16*l*k) := by rw [hk]
    _ = 32*l*k := by ring

end GreedySourceOrder

namespace LargestChildForest
open Finset

theorem composite_iff_source_pair {P : Finset ℕ} {F e : ℕ}
    (G : Forest P F e) (big : 1<F) :
    ¬F.Prime ↔ ∃r∈P,∃q∈P,r∣F ∧ q∣F ∧ r<q := by
  classical
  constructor
  · intro composite
    let S := factors P F
    have nonempty : S.Nonempty := by
      by_contra no
      have f := G.root_product
      change F=∏r∈S,r at f
      rw [Finset.not_nonempty_iff_eq_empty.mp no,Finset.prod_empty] at f
      omega
    have largest := Finset.mem_filter.mp (pick_mem nonempty)
    have side : (sides S).Nonempty := by
      by_contra no
      have f := G.root_product.trans (split _)
      change F=(∏r∈sides S,r)*pick S at f
      rw [Finset.not_nonempty_iff_eq_empty.mp no,Finset.prod_empty,one_mul] at f
      exact composite (f ▸ (G.ordinary _ largest.1).1)
    obtain ⟨r,hr⟩ := side
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hr
    exact ⟨r,(mem_filter.mp mem).1,_,largest.1,(mem_filter.mp mem).2,largest.2,
      (le_pick mem).lt_of_ne ne⟩
  · rintro ⟨r,hr,q,hq,dr,dq,lt⟩ prime
    have er := (Nat.prime_dvd_prime_iff_eq (G.ordinary r hr).1 prime).mp dr
    have eq := (Nat.prime_dvd_prime_iff_eq (G.ordinary q hq).1 prime).mp dq
    omega

theorem top_bound_forces_composite_index {P : Finset ℕ} {e l K : ℕ}
    (G : Forest P (primeFibre l) e) (big : 1<primeFibre l)
    (seed : 257*primeFibre l=2^(8*l)+1) (hl : l.Prime)
    (cap : ∀r∈P,∀q∈P,r∣primeFibre l → q∣primeFibre l → r<q → r≤K)
    (comp : ¬(primeFibre l).Prime) : 32*l<K := by
  obtain ⟨r,hr,q,hq,dr,dq,lt⟩ := (composite_iff_source_pair G big).mp comp
  have sub : primeFibre l∣256^l+1 := by
    rw [pow_mul] at seed
    exact ⟨257,seed.symm.trans (Nat.mul_comm ..)⟩
  obtain ⟨rp,r2,r257⟩ := G.ordinary r hr
  have lower := GreedySourceOrder.root_congruence hl rp r2 r257 (dr.trans sub)
  have bound := Nat.le_of_dvd (by have := rp.two_le; omega : 0<r-1) lower
  have upper : r≤K := cap r hr q hq dr dq lt
  have positive := rp.pos
  exact (lt_of_le_of_lt bound (Nat.sub_one_lt positive.ne')).trans_le upper

theorem composite_index_bounds_top {P : Finset ℕ} {e l L : ℕ}
    (G : Forest P (primeFibre l) e) (big : 1<primeFibre l)
    (comp : ¬(primeFibre l).Prime  →  l≤L) :
    ∀r∈P,∀q∈P,r∣primeFibre l → q∣primeFibre l → r<q → r≤256^L+1 := by
  intro r hr q hq dr dq lt
  have bound := comp ((composite_iff_source_pair G big).mpr ⟨r,hr,q,hq,dr,dq,lt⟩)
  exact ((Nat.le_of_dvd (by omega : 0<primeFibre l) dr).trans (Nat.div_le_self _ _)).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) bound) 1)

theorem reachable_bounds {P : Finset ℕ} {e F u p : ℕ} (G : Forest P F e) (hu : u∈P)
    (walk : Relation.ReflTransGen (fun x y => x∈P ∧ y∈P ∧ y∣x+1) u p) :
    p∈P ∧ p≤u := by
  induction walk with
  | refl => exact ⟨hu,le_rfl⟩
  | tail prior xy ih =>
    exact ⟨xy.2.1,(smaller G xy.1 (Finset.mem_filter.mpr xy.2)).le.trans ih.2⟩

theorem every_child_bounded_at_bounded_index {P : Finset ℕ} {e l L u p r : ℕ}
    (G : Forest P (primeFibre l) e) (big : 1<primeFibre l)
    (bound : l≤L) (hu : u∈P) (du : u∣primeFibre l)
    (walk : Relation.ReflTransGen (fun x y => x∈P ∧ y∈P ∧ y∣x+1) u p)
    (hr : r∈P) (dr : r∣p+1) : r≤256^L+1 := by
  obtain ⟨hp,pu⟩ := reachable_bounds G hu walk
  have rp := smaller G hp (Finset.mem_filter.mpr ⟨hr,dr⟩)
  have uf := Nat.le_of_dvd (by omega : 0<primeFibre l) du
  exact (rp.le.trans (pu.trans uf)).trans ((Nat.div_le_self _ _).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) bound) 1))

end LargestChildForest

namespace LargestChildForest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3 (exclude_seed_multiple seed_valuation)

theorem official_prime_index_forest {n l : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (ha : padicValNat 2 n%16=8) (hl : l.Prime) (dl : l∣padicValNat 2 n/8) :
    let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257}:Finset ℕ))
    Forest P (primeFibre l) (n.factorization 257) ∧ 1<primeFibre l ∧
      257*primeFibre l=2^(8*l)+1 := by
  classical
  let a := padicValNat 2 n
  let e := n.factorization 257
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257}:Finset ℕ))
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn,hsimple⟩ := simple_of_unique_repeated hn.2.ne' sole
  obtain ⟨hP,balance⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  change (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p) at balance
  obtain ⟨_,root,unique,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP (prime_dvd_prime_pow hz) balance
  have notDvd := exclude_seed_multiple (P:=P) ha
    (fun p pp p2 p257 => root p pp p2 (by simpa only [Finset.mem_singleton] using p257))
    (unique 3 (by decide) (by decide) (by decide))
  have seed : (2^a+1).factorization 257=1 := seed_valuation ha notDvd
  have he : 0 < e := hz.factorization_pos_of_dvd hn.2.ne' hzn
  have ordinary (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 ∧ p≠257 :=
    ⟨(hP p hp).1,(hP p hp).2,fun h => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton.mpr h)⟩
  let m := a/8
  have residue : a%16=8 := ha
  have odd : Odd m := ⟨a/16,by dsimp [m]; omega⟩
  have split : a=8*m := by dsimp [m]; omega
  rw [split] at balance seed

  exact prime_index_forest ordinary balance he seed odd hl dl

/-- The uniform top subgoal is equivalent to finiteness in the index for the
composite quotient case alone. -/
theorem uniform_source_iff :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R1.H2 ↔
    ∀ E : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n  → 
      (∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)  → 
      padicValNat 2 n%16=8  →  Even (n.factorization 257)  → 
      n.factorization 257≤E  →  ∀l : ℕ, l.Prime  →  l∣padicValNat 2 n/8  → 
      ¬(primeFibre l).Prime  →  l≤L := by
  constructor
  · intro all E
    obtain ⟨K,cap⟩ := all E
    refine ⟨K,?_⟩
    intro n hn sole ha even he l hl dl comp
    obtain ⟨G,big,eq⟩ := official_prime_index_forest hn sole ha hl dl
    have sharp := top_bound_forces_composite_index G big eq hl
      (cap n hn sole ha even he l hl dl) comp
    omega
  · intro all E
    obtain ⟨L,hL⟩ := all E
    refine ⟨256^L+1,?_⟩
    intro n hn sole ha even he l hl dl
    obtain ⟨G,big,_⟩ := official_prime_index_forest hn sole ha hl dl
    exact composite_index_bounds_top G big (hL n hn sole ha even he l hl dl)


/-- Given the source step, the shift step can be restricted to prime F. A
composite F is already bounded, as are all its descendants. -/
theorem shifts_iff_prime_source
    (top : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R1.H2) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R1.H3 ↔
    ∀ E : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n  → 
      (∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)  → 
      padicValNat 2 n%16=8  →  Even (n.factorization 257)  → 
      n.factorization 257≤E  →  ∀l : ℕ, l.Prime  →  l∣padicValNat 2 n/8  → 
      (primeFibre l).Prime  → 
      let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257}:Finset ℕ))
      ∀u∈P,u∣primeFibre l  →  ∀p : ℕ,Relation.ReflTransGen (fun x y => x∈P ∧ y∈P ∧ y∣x+1) u p  → 
      ∀ r∈P,∀q∈P,r∣p+1 → q∣p+1 → r<q → r≤K := by
  constructor
  · intro all E
    obtain ⟨K,cap⟩ := all E
    exact ⟨K,fun n hn sole ha even he l hl dl _ => cap n hn sole ha even he l hl dl⟩
  · intro restricted E
    obtain ⟨K,primecase⟩ := restricted E
    obtain ⟨L,indices⟩ := uniform_source_iff.mp top E
    refine ⟨max K (256^L+1),?_⟩
    intro n hn sole ha even he l hl dl
    dsimp only
    intro u hu du p walk r hr q hq dr dq lt
    by_cases prime : (primeFibre l).Prime
    · exact (primecase n hn sole ha even he l hl dl prime u hu du p walk r hr q hq dr dq lt).trans
        (le_max_left _ _)
    · obtain ⟨G,big,_⟩ := official_prime_index_forest hn sole ha hl dl
      have bd := indices n hn sole ha even he l hl dl prime
      exact (every_child_bounded_at_bounded_index G big bd hu du walk hr dr).trans (le_max_right _ _)

#print axioms shifts_iff_prime_source

#print axioms uniform_source_iff
end LargestChildForest
