import RepeatedDivisorForest

/-! Coprime divisors of the repeated source have disjoint ordinary
descendants. The local leaf counts can be added inside the global forest. -/
namespace RepeatedSourceDisjoint
open Finset RepeatedSource257 LargestChildForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)

variable {a e : ℕ} {P : Finset ℕ}

theorem disjoint (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    {F G : ℕ} (df : F∣1+257^e) (dg : G∣1+257^e) (cop : F.Coprime G) :
    Disjoint (descendants P F) (descendants P G) := by
  classical
  have hk : ∀w : ℕ,w.Prime → w∣257^e → w∈({257}:Finset ℕ) :=
    fun w hw hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hw (by norm_num)).mp
      (hw.dvd_of_dvd_pow hd))
  obtain ⟨_,_,_,_,_,_,_,free⟩ := facts (fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩) hk bal
  let R := fun x y => x∈P ∧ y∈P ∧ y∣x+1
  have backwards {s p : ℕ} (path : Relation.ReflTransGen R s p) :
      p∈descendants P F → s∈descendants P F := by
    induction path with
    | refl => exact id
    | tail _ edge ih =>
      exact fun mem => ih ((edge_iff pr bal df edge.1 edge.2.1 edge.2.2).mpr mem)
  apply Finset.disjoint_left.mpr
  intro p pf pg
  obtain ⟨_,s,sp,sg,path⟩ := mem_filter.mp pg
  obtain ⟨_,r,_,rf,back⟩ := mem_filter.mp (backwards path pf)
  cases back with
  | refl =>
    have hd := Nat.dvd_gcd rf sg
    rw [cop.gcd_eq_one] at hd
    exact (pr _ sp).1.not_dvd_one hd
  | tail _ edge =>
    exact free _ (pr _ sp).1 (pr _ sp).2.1 (by simpa using (pr _ sp).2.2)
      (sg.trans dg) _ edge.1 edge.2.2

theorem children_eq (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    {F p : ℕ} (df : F∣1+257^e) (hp : p∈descendants P F) :
    children (descendants P F) p=children P p := by
  classical
  have sub : descendants P F⊆P := filter_subset _ _
  ext q
  constructor
  · intro h
    obtain ⟨hq,hd⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨sub hq,hd⟩
  · intro h
    obtain ⟨hq,hd⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(edge_iff pr bal df (sub hp) hq hd).mp hp,hd⟩

theorem leaf_budget {ι : Type*} (D : Finset ι) (H : ι→ℕ)
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (divides : ∀i∈D,H i∣1+257^e)
    (cop : (D : Set ι).Pairwise (fun i j=>(H i).Coprime (H j))) :
    (∑i∈D,((descendants P (H i)).filter (fun p=>children (descendants P (H i)) p=∅)).card) ≤
      (P.filter (fun p=>children P p=∅)).card := by
  classical
  let T := fun i=>descendants P (H i)
  let L := fun i=>(T i).filter (fun p=>children (T i) p=∅)
  have sep : (D : Set ι).PairwiseDisjoint L := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro p pi pj
    exact Finset.disjoint_left.mp (disjoint pr bal (divides i hi) (divides j hj) (cop hi hj ne))
      (mem_filter.mp pi).1 (mem_filter.mp pj).1
  have sub : D.biUnion L⊆P.filter (fun p=>children P p=∅) := by
    intro p hp
    obtain ⟨i,hi,pl⟩ := mem_biUnion.mp hp
    obtain ⟨pt,leaf⟩ := mem_filter.mp pl
    have eq := children_eq pr bal (divides i hi) pt
    exact mem_filter.mpr ⟨(mem_filter.mp pt).1,eq.symm.trans leaf⟩
  have card := card_le_card sub
  rw [card_biUnion sep] at card
  exact card

#print axioms disjoint
#print axioms children_eq
#print axioms leaf_budget
end RepeatedSourceDisjoint
