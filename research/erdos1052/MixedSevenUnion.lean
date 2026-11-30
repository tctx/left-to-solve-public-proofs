import GlobalPrimePower315
import MixedSevenExact
import ActualRadicalCyclotomicEnvelope

/-! Track the exact mod-29 residue through arbitrarily many fresh-factor
cyclotomic quotients, starting with a prime congruent to -1 modulo 7. -/
namespace MixedCyclotomicSeven

abbrev i7 (n : Nat) : Fin 7 := ⟨n%7,Nat.mod_lt _ (by decide)⟩
abbrev i29 (n : Nat) : Fin 29 := ⟨n%29,Nat.mod_lt _ (by decide)⟩
def root (a : Fin 7) := 257^a.val%29
def plus (a : Fin 7) := (root a+1)%29

private theorem base (a : Nat) : (257^a+1)%29=plus (i7 a) := by
  have z := Nat.mod_add_div a 7
  have h : 257^a%29=257^(a%7)%29 := by
    calc
      257^a%29 = (257^(a%7)*((257^7)^(a/7)))%29 := by rw [←Nat.pow_mul,←Nat.pow_add,z]
      _ = _ := by rw [Nat.mul_mod,Nat.pow_mod (257^7),show 257^7%29=1 by decide,Nat.one_pow]; simp
  rw [Nat.add_mod,h]
  rfl

private theorem seedTable : ∀a : Fin 7,∀z : Fin 29,
    z.val*plus a%29=plus (a*6) → z.val=root (a*6) := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem updateTable : ∀a c q : Fin 7,∀z : Fin 29,
    z.val*root (a*c)%29=root ((a*q)*c) → z.val=root (a*(c*(q-1))) := by decide +kernel

private theorem nontrivial : ∀a c : Fin 7,a≠0 → c≠0 → root (a*c)≠1 := by decide +kernel
private theorem nonzero : ∀c q : Fin 7,c≠0 → q≠1 → c*(q-1)≠0 := by decide +kernel

private theorem product (a q : Nat) : i7 (a*q)=i7 a*i7 q := by
  apply Fin.ext
  exact Nat.mul_mod a q 7

open MixedCyclotomicTower (Quotient)

inductive Tower : (Nat→Nat) → Prop
  | seed {q F} (res : i7 q=6) (eq : Quotient q (fun a=>257^a+1) F) : Tower F
  | step {q F G} (old : Tower F) (moves : i7 q≠1) (eq : Quotient q F G) : Tower G

theorem signature {F : Nat→Nat} (h : Tower F) :
    ∃c : Fin 7,c≠0 ∧ ∀a,F a%29=root (i7 a*c) := by
  induction h with
  | @seed q F res eq =>
    refine ⟨6,by decide,?_⟩
    intro a
    have mul := congrArg (fun v=>v%29) (eq a)
    change (F a*(257^a+1))%29=(257^(a*q)+1)%29 at mul
    rw [Nat.mul_mod,base,base,product,res] at mul
    exact seedTable (i7 a) (i29 (F a)) mul
  | @step q F G old moves eq ih =>
    obtain ⟨c,nz,prev⟩ := ih
    refine ⟨c*(i7 q-1),nonzero c _ nz moves,?_⟩
    intro a
    have mul := congrArg (fun v=>v%29) (eq a)
    change (G a*F a)%29=F (a*q)%29 at mul
    rw [Nat.mul_mod,prev,prev,product] at mul
    exact updateTable (i7 a) c (i7 q) (i29 (G a)) mul

theorem not_one {F a} (h : Tower F) (unit : a%7≠0) : F a%29≠1 := by
  obtain ⟨c,nz,eq⟩ := signature h
  rw [eq]
  exact nontrivial _ c (fun bad=>unit (congrArg Fin.val bad)) nz

#print axioms signature
#print axioms not_one
end MixedCyclotomicSeven

/-! A prime congruent to minus one modulo seven seeds a character in the
actual mod-29 cyclotomic values. Combine its divisors with every existing
mod-11 witness, using a set union so that each label contributes once. -/
namespace MixedSevenUnion
open Finset Polynomial LargestChildForest BinaryFibreFactorization MixedCyclotomicEleven
open private MixedCyclotomicEleven.expand_value MixedCyclotomicEleven.two from MixedCyclotomicValue
open private OddFibreResidues.cast_fibre OddFibreResidues.not_power from DivisorFibreLeafCensus
open private PrimePower315Leaves.forest from GlobalPrimePower315

inductive Index : ℕ → Prop
  | seed {q : ℕ} (prime : q.Prime) (odd : q≠2) (inv : MixedCyclotomicSeven.i7 q=6) : Index (2*q)
  | step {n q : ℕ} (prev : Index n) (pr : q.Prime) (fresh : ¬q∣n)
      (move : MixedCyclotomicSeven.i7 q≠1) : Index (n*q)

theorem value_not_one {n a : ℕ} (idx : Index n) (unit : a%7≠0) : value n (257^a)%29≠1 := by
  have tower : MixedCyclotomicSeven.Tower (fun t=>value n (257^t)) := by
    induction idx with
    | @seed q prime odd inv =>
      apply MixedCyclotomicSeven.Tower.seed inv
      intro t
      have fresh : ¬q∣2 := fun d=>odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d)
      simpa only [MixedCyclotomicEleven.two,←pow_mul] using MixedCyclotomicEleven.expand_value prime fresh (257^t)
    | @step n q prev prime fresh move ih =>
      apply MixedCyclotomicSeven.Tower.step ih move
      intro t
      simpa only [←pow_mul] using MixedCyclotomicEleven.expand_value prime fresh (257^t)
  exact MixedCyclotomicSeven.not_one (F:=fun t=>value n (257^t)) (a:=a) tower unit

private theorem index_of_set {q : ℕ} (pq : q.Prime) (inv : q%7=6) (S : Finset ℕ)
    (good : ∀r∈S,r.Prime ∧ r≠2 ∧ r≠q ∧ r%7≠1) : Index (2*q*∏r∈S,r) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using Index.seed pq (by intro eq; omega) (Fin.ext inv)
  | insert r S absent ih =>
    obtain ⟨pr,r2,rq,move⟩ := good r (mem_insert_self ..)
    have rest := fun t (ht : t∈S)=>good t (mem_insert_of_mem ht)
    have fresh : ¬r∣2*q*∏t∈S,t := by
      intro div
      rcases pr.dvd_mul.mp div with small|big
      · rcases pr.dvd_mul.mp small with h|h
        · exact r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
        · exact rq ((Nat.prime_dvd_prime_iff_eq pr pq).mp h)
      · obtain ⟨t,ht,hd⟩ := (pr.prime.dvd_finsetProd_iff id).mp big
        have same : r=t := (Nat.prime_dvd_prime_iff_eq pr (rest t ht).1).mp hd
        exact absent (by simpa [same] using ht)
    have step := Index.step (ih rest) pr fresh (fun h=>move (congrArg Fin.val h))
    simpa only [prod_insert absent,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using step

def inverse7 (d : ℕ) : Prop := Squarefree d ∧ (∀r∈d.primeFactors,r%7≠1) ∧ ∃q∈d.primeFactors,q%7=6

theorem physical {d a : ℕ} (odd : Odd d) (eligible : inverse7 d) (unit : a%7≠0) :
    fibre (257^a) d%29≠1 := by
  obtain ⟨sf,move,q,hq,inv⟩ := eligible
  have pq := (Nat.mem_primeFactors.mp hq).1
  have idx := index_of_set pq inv (d.primeFactors.erase q) (by
    intro r hr
    obtain ⟨ne,mem⟩ := mem_erase.mp hr
    obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp mem
    have r2 : r≠2 := by intro eq; subst r; obtain ⟨m,hm⟩:=odd; omega
    exact ⟨pr,r2,ne,move r mem⟩)
  have prod : q*(∏r∈d.primeFactors.erase q,r)=d :=
    (Finset.mul_prod_erase d.primeFactors id hq).trans (Nat.prod_primeFactors_of_squarefree sf)
  rw [Nat.mul_assoc,prod] at idx
  exact value_not_one idx unit

/-- The label 533=13·41 is a concrete strict addition to the mod-11
criterion in every dyadic valuation class. -/
theorem strict_example (k : ℕ) : fibre (257^(2^k)) 533%11=1 ∧ fibre (257^(2^k)) 533%29≠1 := by
  have fresh : Fresh [13,41] (2*533) :=
    Fresh.step (Fresh.step Fresh.base (by decide : Nat.Prime 41) (by decide))
      (by decide : Nat.Prime 13) (by decide)
  have flat : ∀a : Fin 5,MixedCyclotomicSignature.table [13,41] a=1 := by decide +kernel
  have sig := MixedCyclotomicSignature.signature (source_chain fresh) (2^k)
  have exact11 := sig.trans (flat _)
  have ix : Index (2*533) := Index.step (n:=2*41) (q:=13)
    (Index.seed (by decide : Nat.Prime 41) (by decide) (by decide))
    (by decide : Nat.Prime 13) (by decide) (by decide)
  have unit : (2:ℕ)^k%7≠0 := fun h=>(by decide : ¬7∣2)
    ((by decide : Nat.Prime 7).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))
  exact ⟨congrArg Fin.val exact11,value_not_one ix unit⟩

noncomputable def legacy (k u : ℕ) := u.divisors.filter (fun d=>d≠1 ∧ fibre (257^(2^k)) d%11≠1)
noncomputable def seven (u : ℕ) : Finset ℕ := by
  classical
  exact u.divisors.filter (fun d=>d≠1 ∧ inverse7 d)

noncomputable def obstructed (k u : ℕ) :=
  u.divisors.filter (fun d=>d≠1 ∧ let F := fibre (257^(2^k)) d; F%11≠1 ∨ F%19≠1 ∨ F%29≠1)

theorem full_budget {a k u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 19≤k) (hu : Odd u) :
    u.divisors.card+1+(obstructed k u).card≤(P.filter (fun p=>children P p=∅)).card := by
  classical
  let b := (257:ℕ)^(2^k)
  apply MixedFibreLeafCensus.of_local pr bal seed (by omega) hu (filter_subset _ _)
    (fun hd=>(mem_filter.mp hd).2.1 rfl)
  intro d hd T c G
  obtain ⟨mem,ne,cut⟩ := mem_filter.mp hd
  have odd := Odd.of_dvd_nat hu (Nat.dvd_of_mem_divisors mem)
  have pos := Nat.pos_of_mem_divisors mem
  have big : 1<d := by omega
  have common := OddFibreResidues.common (by omega : 3≤k) big odd
  have bd : (b:ZMod 134217728)=1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Singleton315Values.big_dyadic hk)
  have fd : ((fibre b d:ℕ):ZMod 134217728)=1 := by
    rw [OddFibreResidues.cast_fibre b d 134217728 (Nat.one_le_pow (2^k) 257 (by decide)),bd,
      eval_one_cyclotomic_not_prime_pow (OddFibreResidues.not_power big odd)]
  have fr : fibre b d%134217728=1 := (ZMod.natCast_eq_natCast_iff _ _ _).mp fd
  have dy : 134217728∣fibre b d-1 := by clear * - fr; omega
  apply PrimePower315Leaves.forest G _ common.1 dy
  exact cut

theorem union_budget {a k u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 19≤k) (hu : Odd u) :
    u.divisors.card+1+(legacy k u ∪ seven u).card ≤ (P.filter (fun p=>children P p=∅)).card := by
  classical
  let b := (257:ℕ)^(2^k)
  have unit : (2:ℕ)^k%7≠0 := fun h=>(by decide : ¬7∣2)
    ((by decide : Nat.Prime 7).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))
  have facts (d : ℕ) (hd : d∈legacy k u ∪ seven u) :
      d∈u.divisors ∧ d≠1 ∧ (fibre b d%11≠1 ∨ fibre b d%29≠1) := by
    rcases mem_union.mp hd with five|s
    · obtain ⟨mem,ne,cut⟩ := mem_filter.mp five
      exact ⟨mem,ne,Or.inl cut⟩
    · obtain ⟨mem,ne,elig⟩ := mem_filter.mp s
      exact ⟨mem,ne,Or.inr (physical (Odd.of_dvd_nat hu (Nat.dvd_of_mem_divisors mem)) elig unit)⟩
  have sub : legacy k u ∪ seven u ⊆ obstructed k u := by
    intro d hd
    obtain ⟨mem,ne,cut⟩ := facts d hd
    exact mem_filter.mpr ⟨mem,ne,cut.imp_right Or.inr⟩
  have count := card_le_card sub
  have total := full_budget pr bal seed hk hu
  omega

#print axioms full_budget
#print axioms value_not_one
#print axioms physical
#print axioms union_budget
end MixedSevenUnion

namespace MixedSevenUnion
open Finset BinaryFibreFactorization LargestChildForest MixedCyclotomicEleven
open MixedSevenExact (i7 i29 state exceptionalAt)

private theorem factor_in_list {q : ℕ} (pr : q.Prime) : ∀s : List ℕ,q∣s.prod → ∃r∈s,q∣r
  | [],h => False.elim (pr.not_dvd_one h)
  | r::s,h => by
    rcases pr.dvd_mul.mp h with a|b
    · exact ⟨r,by simp,a⟩
    · obtain ⟨t,ht,dt⟩ := factor_in_list pr s b
      exact ⟨t,List.mem_cons_of_mem _ ht,dt⟩

private theorem fresh_list (s : List ℕ) (nd : s.Nodup) (all : ∀q∈s,q.Prime ∧ q≠2) :
    Fresh s (2*s.prod) := by
  induction s with
  | nil => simpa using Fresh.base
  | cons q s ih =>
    obtain ⟨prime,odd⟩ := all q (by simp)
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp nd
    have others := fun p (h : p∈s)=>all p (List.mem_cons_of_mem _ h)
    have free : ¬q∣2*s.prod := by
      intro h
      rcases prime.dvd_mul.mp h with a|b
      · exact odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp a)
      · obtain ⟨t,ht,dv⟩ := factor_in_list prime s b
        have eq := (Nat.prime_dvd_prime_iff_eq prime (others t ht).1).mp dv
        exact absent (by simpa only [eq] using ht)
    simpa only [List.prod_cons,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
      Fresh.step (ih rest others) prime free

theorem exact_mod29 {d a : ℕ} (sf : Squarefree d) (odd : Odd d)
    (allowed : ∀q∈d.primeFactorsList,MixedSevenExact.allowed (i7 q)) (unit : i7 a≠0) :
    fibre (257^a) d%29=1 ↔ 3*(state d.primeFactorsList).m+(state d.primeFactorsList).n=4 ∧
      i7 a*(state d.primeFactorsList).u=exceptionalAt (state d.primeFactorsList).m := by
  have fresh := fresh_list d.primeFactorsList sf.nodup_primeFactorsList (by
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactorsList hp,?_⟩
    have div := Nat.dvd_of_mem_primeFactorsList hp
    intro eq; subst p
    obtain ⟨b,hb⟩:=odd; omega)
  rw [Nat.prod_primeFactorsList sf.ne_zero] at fresh
  have h := MixedSevenExact.exact_exception (source_chain fresh) allowed unit
  exact ⟨fun z=>h.mp (Fin.ext z),fun e=>congrArg Fin.val (h.mpr e)⟩

def nonexceptional (k d : ℕ) : Prop := Squarefree d ∧
  (∀q∈d.primeFactorsList,MixedSevenExact.allowed (i7 q)) ∧
  ¬(3*(state d.primeFactorsList).m+(state d.primeFactorsList).n=4 ∧
    i7 (2^k)*(state d.primeFactorsList).u=exceptionalAt (state d.primeFactorsList).m)

noncomputable def moving (k u : ℕ) : Finset ℕ := by
  classical
  exact u.divisors.filter (fun d=>d≠1 ∧ nonexceptional k d)

theorem classified_union {a k u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 19≤k) (hu : Odd u) :
    u.divisors.card+1+(legacy k u ∪ seven u ∪ moving k u).card≤(P.filter (fun p=>children P p=∅)).card := by
  classical
  have uz : (2:ℕ)^k%7≠0 := fun h=>(by decide : ¬7∣2)
    ((by decide : Nat.Prime 7).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))
  have unit : i7 (2^k)≠0 := fun h=>uz (congrArg Fin.val h)
  have sub : legacy k u ∪ seven u ∪ moving k u ⊆ obstructed k u := by
    intro d hd
    rcases mem_union.mp hd with old|new
    · rcases mem_union.mp old with five|sevenH
      · obtain ⟨mem,ne,yes⟩ := mem_filter.mp five
        exact mem_filter.mpr ⟨mem,ne,Or.inl yes⟩
      · obtain ⟨mem,ne,elig⟩ := mem_filter.mp sevenH
        exact mem_filter.mpr ⟨mem,ne,Or.inr (Or.inr
          (physical (Odd.of_dvd_nat hu (Nat.dvd_of_mem_divisors mem)) elig uz))⟩
    · obtain ⟨mem,ne,sf,ok,escape⟩ := mem_filter.mp new
      have odd := Odd.of_dvd_nat hu (Nat.dvd_of_mem_divisors mem)
      exact mem_filter.mpr ⟨mem,ne,Or.inr (Or.inr (fun eq=>escape ((exact_mod29 sf odd ok unit).mp eq)))⟩
  have count := card_le_card sub
  have total := full_budget pr bal seed hk hu
  omega

#print axioms exact_mod29
#print axioms classified_union
end MixedSevenUnion

namespace MixedSevenUnion
open Finset LargestChildForest BinaryFibreFactorization UniqueFactorizationMonoid

private theorem pure_radical {d a : ℕ} (sf : Squarefree d) (odd : Odd d)
    (moves : ∀p∈d.primeFactors,p%7=2 ∨ p%7=4 ∨ p%7=6) (unit : a%7≠0) :
    fibre (257^a) d%29≠1 := by
  by_cases neg : ∃q∈d.primeFactors,q%7=6
  · apply physical odd _ unit
    exact ⟨sf,fun p hp=>by have := moves p hp; omega,neg⟩
  · have small (p : ℕ) (hp : p∈d.primeFactorsList) : MixedSevenExact.i7 p=2 ∨ MixedSevenExact.i7 p=4 := by
      have mem := Nat.mem_primeFactors.mpr ((Nat.mem_primeFactorsList').mp hp)
      rcases moves p mem with z|z|z
      · exact Or.inl (Fin.ext z)
      · exact Or.inr (Fin.ext z)
      · exact False.elim (neg ⟨p,mem,z⟩)
    have use := exact_mod29 sf odd (fun p hp=>(small p hp).elim Or.inl (fun h=>Or.inr (Or.inr (Or.inl h))))
      (fun eq=>unit (congrArg Fin.val eq))
    intro bad
    have w := (use.mp bad).1
    rw [MixedSevenExact.order_three_classes _ small] at w
    exact (by decide +kernel : ∀m : Fin 6,3*m+0≠4) _ w

theorem twice_divisor_count {a k u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 19≤k) (hu : Odd u)
    (moves : ∀p∈u.primeFactors,p%7=2 ∨ p%7=4 ∨ p%7=6) :
    2*u.divisors.card≤(P.filter (fun p=>children P p=∅)).card := by
  classical
  have hu0 : u≠0 := by obtain ⟨m,hm⟩:=hu; omega
  have no7 : ¬7∣u := by
    intro h
    have z := moves 7 (Nat.mem_primeFactors.mpr ⟨by decide,h,hu0⟩)
    exact (by decide : ¬((7:ℕ)%7=2 ∨ 7%7=4 ∨ 7%7=6)) z
  have all : u.divisors.erase 1 ⊆ obstructed k u := by
    intro d hd
    obtain ⟨ne,mem⟩ := mem_erase.mp hd
    have div := Nat.dvd_of_mem_divisors mem
    have odd := Odd.of_dvd_nat hu div
    have pos := Nat.pos_of_mem_divisors mem
    have fr : fibre (257^(2^k)) d=fibre (257^(2^k*(d/radical d))) (radical d) := by
      simpa only [pow_mul] using fibre_radical (257^(2^k)) pos
    have unit : (2^k*(d/radical d))%7≠0 := by
      intro z
      rcases (by decide : Nat.Prime 7).dvd_mul.mp (Nat.dvd_of_mod_eq_zero z) with l|r
      · exact (by decide : ¬7∣2) ((by decide : Nat.Prime 7).dvd_of_dvd_pow l)
      · exact no7 ((r.trans (Nat.div_dvd_of_dvd radical_dvd_self)).trans div)
    have move (p : ℕ) (hp : p∈(radical d).primeFactors) := moves p
      (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
        ((Nat.dvd_of_mem_primeFactors hp).trans radical_dvd_self).trans div,hu0⟩)
    have good := pure_radical squarefree_radical (Odd.of_dvd_nat odd radical_dvd_self) move unit
    exact mem_filter.mpr ⟨mem,ne,Or.inr (Or.inr (by simpa only [fr] using good))⟩
  have count := card_le_card all
  rw [card_erase_of_mem (Nat.mem_divisors.mpr ⟨one_dvd u,hu0⟩)] at count
  have pos : 0<u.divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd u,hu0⟩⟩
  have bound := full_budget pr bal seed hk hu
  omega

#print axioms twice_divisor_count
end MixedSevenUnion
