import Fixed257ActualDivisorCount
import Mathlib.NumberTheory.Primorial

/-! Canonical largest-child paths in a subfactor of the binary seed.
The supply and valuation identities come from Fixed257ActualDivisorCount
and its public Erdős 1052 unitary-product ancestors. -/
namespace LargestChildForest
open Finset

def factors (P : Finset ℕ) (X : ℕ) := P.filter (fun r => r ∣ X)
def children (P : Finset ℕ) (p : ℕ) := factors P (p+1)
noncomputable def pick (S : Finset ℕ) := if h : S.Nonempty then S.max' h else 1
noncomputable def sides (S : Finset ℕ) := S.erase (pick S)

theorem pick_mem {S : Finset ℕ} (h : S.Nonempty) : pick S ∈ S := by
  simp only [pick,dif_pos h]
  exact S.max'_mem h

theorem le_pick {S : Finset ℕ} {p : ℕ} (hp : p∈S) : p≤pick S := by
  have h : S.Nonempty := ⟨p,hp⟩
  simp only [pick,dif_pos h]
  exact S.le_max' p hp

theorem split (S : Finset ℕ) : (∏ r∈S,r)= (∏r∈sides S,r)*pick S := by
  by_cases h : S.Nonempty
  · simpa [sides,Nat.mul_comm] using (Finset.mul_prod_erase S id (pick_mem h)).symm
  · have eq := Finset.not_nonempty_iff_eq_empty.mp h
    simp [eq,sides,pick]

inductive Trace (P : Finset ℕ) : ℕ → List ℕ → Prop
  | leaf {p} (mem : p∈P) (stop : children P p=∅) : Trace P p [p]
  | step {p ps} (mem : p∈P) (nonempty : (children P p).Nonempty)
      (next : Trace P (pick (children P p)) ps) : Trace P p (p::ps)

structure Forest (P : Finset ℕ) (F e : ℕ) : Prop where
  ordinary : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257
  root_product : F=∏r∈factors P F,r
  shift_product : ∀ p∈P, p+1=2^(p+1).factorization 2 * 257^(p+1).factorization 257 *
    ∏r∈children P p,r
  owner : ∀ r∈P, ∀ p∈P, ∀ q∈P, r∣p+1 → r∣q+1 → p=q
  root_free : ∀ r∈factors P F, ∀ p∈P, ¬r∣p+1
  charge : 1+∑p∈P,(p+1).factorization 257=e

-- Prime-power grouping adapted from Fixed257CanonicalFibre.grouped.
private theorem fact_pow_apply {p : ℕ} (hp : p.Prime) (e q : ℕ) :
    (p^e).factorization q = if p=q then e else 0 := by
  rw [hp.factorization_pow, Finsupp.single_apply]

private theorem fact_prod_primes {T : Finset ℕ} (hT : ∀ p∈T,p.Prime) (q : ℕ) :
    (∏ p∈T,p).factorization q = if q∈T then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => (hT p hp).ne_zero)]
  calc
    ∑ p∈T,p.factorization q = ∑ p∈T, if p=q then 1 else 0 := by
      apply sum_congr rfl
      intro p hp
      simpa only [pow_one] using fact_pow_apply (hT p hp) 1 q
    _ = _ := Finset.sum_ite_eq' T q (fun _ => 1)

private theorem grouped {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
    (hT : ∀ p∈T,p.Prime ∧ p≠2 ∧ p≠257)
    (hsupp : ∀ p, p.Prime → p≠2 → p≠257 → (p∣X ↔ p∈T))
    (hsimple : ∀ p∈T, ¬p^2∣X) :
    X = 2^X.factorization 2 * 257^X.factorization 257 * ∏ p∈T,p := by
  have prod_ne : ∏ p∈T,p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).1.ne_zero
  apply Nat.eq_of_factorization_eq hX (mul_ne_zero (by positivity) prod_ne)
  intro q
  rw [Nat.factorization_mul (by positivity) prod_ne, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    fact_pow_apply Nat.prime_two, fact_pow_apply (by norm_num : Nat.Prime 257),
    fact_prod_primes (fun p hp => (hT p hp).1)]
  by_cases q2 : q=2
  · subst q
    simp [show 2∉T from fun h => (hT 2 h).2.1 rfl]
  by_cases q257 : q=257
  · subst q
    simp [show 257∉T from fun h => (hT 257 h).2.2 rfl]
  simp only [Ne.symm q2,Ne.symm q257,if_false,add_zero,zero_add]
  by_cases hq : q∈T
  · rw [if_pos hq]
    have pr := (hT q hq).1
    have h1 := (pr.dvd_iff_one_le_factorization hX).mp ((hsupp q pr q2 q257).mpr hq)
    have h2 : ¬2 ≤ X.factorization q :=
      fun he => hsimple q hq ((pr.pow_dvd_iff_le_factorization hX).mpr he)
    omega
  · rw [if_neg hq]
    by_cases pr : q.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun h => hq ((hsupp q pr q2 q257).mp h))
    · exact Nat.factorization_eq_zero_of_not_prime X pr

theorem forest_of_balance {a e F : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (he : 0<e) (seed : (2^a+1).factorization 257=1)
    (divF : F∣2^a+1) (f2 : ¬2∣F) (f257 : ¬257∣F) : Forest P F e := by
  have hz : Nat.Prime 257 := by norm_num
  have core (r : ℕ) (rp : r.Prime) (rd : r∣257^e) : r∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp hz).mp (rp.dvd_of_dvd_pow rd))
  have excl {r : ℕ} (h : r≠257) : r∉({257}:Finset ℕ) := by simpa using h
  obtain ⟨sh,rt,unique,free,rsq,csq,_,_⟩ := OriginalSupply.facts
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) core bal
  refine ⟨hP,?_,?_,?_,?_,Fixed257CanonicalFibre.all_charge hP bal he seed⟩
  · have nz : F≠0 := fun eq => f2 (by simp [eq])
    have packed := grouped (T:=factors P F) nz (fun r hr => hP r (mem_filter.mp hr).1)
      (fun r pr ne2 ne257 => ⟨fun rd => mem_filter.mpr ⟨rt r pr ne2 (excl ne257) (rd.trans divF),rd⟩,
        fun mem => (mem_filter.mp mem).2⟩) (by
          intro r hr sq
          obtain ⟨pr,ne2,ne257⟩ := hP r (mem_filter.mp hr).1
          exact rsq r pr ne2 (excl ne257) ((by simpa [pow_two] using sq : r*r∣F).trans divF))
    simpa [Nat.factorization_eq_zero_of_not_dvd f2,Nat.factorization_eq_zero_of_not_dvd f257] using packed
  · intro p hp
    apply grouped (Nat.succ_ne_zero p) (fun r hr => hP r (mem_filter.mp hr).1)
    · intro r pr ne2 ne257
      exact ⟨fun rd => mem_filter.mpr ⟨sh r pr ne2 (excl ne257) p hp rd,rd⟩,
        fun mem => (mem_filter.mp mem).2⟩
    · intro r hr sq
      obtain ⟨pr,ne2,ne257⟩ := hP r (mem_filter.mp hr).1
      exact csq r pr ne2 (excl ne257) p hp (by simpa [pow_two] using sq)
  · intro r hr
    obtain ⟨pr,ne2,ne257⟩ := hP r hr
    exact unique r pr ne2 (excl ne257)
  · intro r hr
    obtain ⟨hm,rd⟩ := mem_filter.mp hr
    obtain ⟨pr,ne2,ne257⟩ := hP r hm
    exact free r pr ne2 (excl ne257) (rd.trans divF)

variable {P : Finset ℕ} {F e : ℕ}

theorem smaller (G : Forest P F e) {p r : ℕ} (hp : p∈P) (hr : r∈children P p) : r<p := by
  obtain ⟨rm,div⟩ := mem_filter.mp hr
  have rp := G.ordinary r rm
  have pp := G.ordinary p hp
  have ro := rp.1.eq_two_or_odd.resolve_left rp.2.1
  have po := pp.1.eq_two_or_odd.resolve_left pp.2.1
  have le := Nat.le_of_dvd (by omega : 0<p+1) div
  have ne : r≠p := by
    rintro rfl
    exact rp.1.not_dvd_one ((Nat.dvd_add_right (dvd_refl r)).mp div)
  omega

theorem exists_trace (G : Forest P F e) (p : ℕ) (hp : p∈P) : ∃ ps, Trace P p ps := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases nonempty : (children P p).Nonempty
    · have mem := pick_mem nonempty
      obtain ⟨xs,tail⟩ := ih _ (smaller G hp mem) (mem_filter.mp mem).1
      exact ⟨p::xs,.step hp nonempty tail⟩
    · exact ⟨[p],.leaf hp (Finset.not_nonempty_iff_eq_empty.mp nonempty)⟩

theorem trace_properties (G : Forest P F e) {p : ℕ} {xs : List ℕ} (t : Trace P p xs) :
    (∀q∈xs,q∈P ∧ q≤p) ∧ xs.Pairwise (·>·) := by
  induction t with
  | leaf mem stop => simpa using mem
  | @step p ps mem ne tail ih =>
    have small := smaller G mem (pick_mem ne)
    refine ⟨?_,List.pairwise_cons.mpr ⟨?_,ih.2⟩⟩
    · intro q h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨mem,le_rfl⟩
      · exact ⟨(ih.1 q h).1,(ih.1 q h).2.trans small.le⟩
    · intro q h
      exact (ih.1 q h).2.trans_lt small

/-- Every visited prime is in the canonical ordinary descendant set. -/
theorem trace_descendants {p : ℕ} {xs : List ℕ} (t : Trace P p xs)
    (root : p∈Fixed257CanonicalFibre.descendants P F) :
    xs.toFinset ⊆ Fixed257CanonicalFibre.descendants P F := by
  classical
  induction t with
  | leaf mem stop => simpa using root
  | @step p ps mem nonempty tail ih =>
    have hq := mem_filter.mp (pick_mem nonempty)
    obtain ⟨_,r,hr,div,path⟩ := mem_filter.mp root
    have next : pick (children P p)∈Fixed257CanonicalFibre.descendants P F :=
      mem_filter.mpr ⟨hq.1,r,hr,div,path.tail ⟨mem,hq.1,hq.2⟩⟩
    simpa [Finset.insert_subset_iff] using And.intro root (ih next)

noncomputable def sidePool (P : Finset ℕ) (F : ℕ) (V : Finset ℕ) :=
  sides (factors P F) ∪ V.biUnion (fun p => sides (children P p))

theorem side_product (G : Forest P F e) {V : Finset ℕ} (sub : V⊆P) :
    (∏r∈sides (factors P F),r) * (∏p∈V, ∏r∈sides (children P p),r)
       = ∏r∈sidePool P F V,r := by
  have dis : Set.PairwiseDisjoint (↑V) (fun p => sides (children P p)) := by
    intro p hp q hq ne
    apply Finset.disjoint_left.mpr
    intro r hr hs
    have r1 := mem_filter.mp (Finset.mem_of_mem_erase hr)
    have r2 := mem_filter.mp (Finset.mem_of_mem_erase hs)
    exact ne (G.owner r r1.1 p (sub hp) q (sub hq) r1.2 r2.2)
  have roots : Disjoint (sides (factors P F)) (V.biUnion (fun p => sides (children P p))) := by
    apply Finset.disjoint_left.mpr
    intro r hr hs
    obtain ⟨p,hp,hm⟩ := Finset.mem_biUnion.mp hs
    exact G.root_free r (Finset.mem_of_mem_erase hr) p (sub hp) (mem_filter.mp (Finset.mem_of_mem_erase hm)).2
  rw [sidePool,Finset.prod_union roots,Finset.prod_biUnion dis]

theorem charge_cap (G : Forest P F e) {V : Finset ℕ} (sub : V⊆P) :
    1+∑p∈V,(p+1).factorization 257≤e := by
  rw [←G.charge]
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg sub (by simp)) _

/-- The combined initial and edge multipliers are bounded even on any
subset of the actual path, hence on every high prefix of the run. -/
theorem multiplier_cap (G : Forest P F e) {V : Finset ℕ} (sub : V⊆P) (K : ℕ)
    (small : ∀r∈sidePool P F V,r≤K) :
    (257*(∏r∈sides (factors P F),r)) *
      (∏p∈V, (257^(p+1).factorization 257)*(∏r∈sides (children P p),r))
    ≤ 257^e * primorial K := by
  let S := sidePool P F V
  have all (r : ℕ) (hr : r∈S) : r∈P := by
    rcases Finset.mem_union.mp hr with hm|hm
    · exact (mem_filter.mp (Finset.mem_of_mem_erase hm)).1
    · obtain ⟨p,_,h⟩ := Finset.mem_biUnion.mp hm
      exact (mem_filter.mp (Finset.mem_of_mem_erase h)).1
  have primeSub : S⊆(Finset.range (K+1)).filter Nat.Prime := by
    intro r hr
    exact mem_filter.mpr ⟨mem_range.mpr (by have := small r hr; omega),(G.ordinary r (all r hr)).1⟩
  have cap : (∏r∈S,r)≤primorial K := by
    apply Nat.le_of_dvd (by
      unfold primorial
      exact prod_pos (fun p hp => (mem_filter.mp hp).2.pos))
    exact Finset.prod_dvd_prod_of_subset _ _ id primeSub
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  have eq : (257*(∏r∈sides (factors P F),r)) *
      (257^(∑p∈V,(p+1).factorization 257) * (∏p∈V,∏r∈sides (children P p),r)) =
      257^(1+∑p∈V,(p+1).factorization 257) * ∏r∈S,r := by
    rw [pow_add,pow_one,←side_product G sub]
    ac_rfl
  rw [eq]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (charge_cap G sub)) cap

/-- The exact contribution at every visited vertex, including leaves
(where pick=1), together with its positive dyadic exponent. -/
theorem edge (G : Forest P F e) {p : ℕ} (hp : p∈P) :
    p+1=2^(p+1).factorization 2 *
      (257^(p+1).factorization 257*(∏r∈sides (children P p),r))*pick (children P p) ∧
    0<(p+1).factorization 2 := by
  constructor
  · calc
      _ = _ := G.shift_product p hp
      _ = (2^(p+1).factorization 2 * 257^(p+1).factorization 257) *
          ((∏r∈sides (children P p),r)*pick (children P p)) :=
        congrArg (fun x : ℕ => (2^(p+1).factorization 2 * 257^(p+1).factorization 257)*x) (split _)
      _ = _ := by simp only [Nat.mul_assoc]
  · have odd := (G.ordinary p hp).1.eq_two_or_odd.resolve_left (G.ordinary p hp).2.1
    exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) (by omega)

theorem actual_spine (G : Forest P F e) (big : 1<F) :
    ∃ ps, Trace P (pick (factors P F)) ps ∧ ps.Pairwise (·>·) ∧
      ps.toFinset ⊆ Fixed257CanonicalFibre.descendants P F ∧
      F=(∏r∈sides (factors P F),r)*pick (factors P F) := by
  classical
  have ne : (factors P F).Nonempty := by
    by_contra empty
    have ff := G.root_product
    rw [Finset.not_nonempty_iff_eq_empty.mp empty] at ff
    simp at ff
    omega
  have hm := pick_mem ne
  have mem := mem_filter.mp hm
  obtain ⟨ps,t⟩ := exists_trace G _ mem.1
  have root : pick (factors P F)∈Fixed257CanonicalFibre.descendants P F :=
    mem_filter.mpr ⟨mem.1,_,mem.1,mem.2,Relation.ReflTransGen.refl⟩
  exact ⟨ps,t,(trace_properties G t).2,trace_descendants t root,G.root_product.trans (split _)⟩

#print axioms forest_of_balance
#print axioms actual_spine
#print axioms edge
#print axioms side_product
#print axioms multiplier_cap
end LargestChildForest
