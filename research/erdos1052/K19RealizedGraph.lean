import K19Middle8Semantic

/-! Extract the physically realized supports, including their compulsory placements. -/
namespace K19Middle.PhysicalGraph
open Finset JointSearch JointListKernel

def Realized (I : Input) (F : Bool→Finset ℕ) (d : ℕ) :=
  ∃W : Realization (atKey I (indexKey d)),
    (∀s,W.X s=(F s).filter (·≤I.cutoff)) ∧ Fits W (empty I.pool) ∧
    ∀g∈K19Mandatory.groups,∃s,∀p∈g,p∈W.X s

theorem of_balance (I : Input)
    (cut : 4111≤I.cutoff) (den : 0<I.capD)
    (smooth : ∀{L : Finset ℕ}, (∀x∈L,I.cutoff<x) →
      (∀x∈L,∃k j:ℕ,1≤k ∧ x+1=2^k*257^j) → (∏x∈L,JointClosedCut.B x)≤(I.capN:ℚ)/I.capD)
    {a e d : ℕ} {P : Finset ℕ} {F : Bool→Finset ℕ}
    (pp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (mandatory : compulsoryLabels ⊆ P)
    (sub : ∀s,F s⊆P) (dis : ∀s,Disjoint (F s) (F (!s))) (covered : ∀p∈P,∃s,p∈F s)
    (closed : ∀s p,p∈F s → ∀q∈P,q∣p+1 → q∈F s)
    (dp : 0<d) (dm : d≤524288)
    (window : ∀s,(if s then 2/ratio d-radius else ratio d-radius)<euler (F s) ∧
      euler (F s)<(if s then 2/ratio d+radius else ratio d+radius))
    (inventory : ∀p∈P,p≤I.cutoff → ∃l∈I.pool,l.value=p)
    (ancestors : ∀s v l,l∈I.pool → (I.above.get v).testBit l.index=true →
      l.value∈(F s).filter (·≤I.cutoff) → v∈(F s).filter (·≤I.cutoff))
    (conflicts : ∀s t v l,l∈I.pool → (I.clash.get v).testBit l.index=true →
      v∈(F s).filter (·≤I.cutoff) → l.value∉(F t).filter (·≤I.cutoff)) :
    Realized I F d := by
  have ordinary : ∀p∈P,p.Prime ∧ p≠2 := fun p hp=>⟨(pp p hp).1,(pp p hp).2.1⟩
  let J := atKey I (indexKey d)
  have eb := key_bounds dp dm
  have near (s : Bool) : ((J.low s:ℕ):ℚ)/windowscale<euler (F s) ∧
      euler (F s)<((J.high s:ℕ):ℚ)/windowscale := by
    have b := widen eb.1 eb.2.1 eb.2.2.1 eb.2.2.2 s
    exact ⟨b.1.trans_lt (window s).1,(window s).2.trans_le b.2⟩
  obtain ⟨w,eq⟩ := ListEuler.realization_of_balance (I:=J) ordinary bal sub dis closed
    (show 2≤I.cutoff from (show 2≤4111 by decide).trans cut) den smooth near
    ancestors conflicts
  have assigned : ∀g∈K19Mandatory.groups,∃s,∀p∈g,p∈w.X s := by
    intro g hg
    obtain ⟨s,h⟩ := middle_groups cut mandatory covered closed g hg
    refine ⟨s,?_⟩
    intro p hp
    rw [eq]
    exact h p hp
  have fit : JointListKernel.Fits w (empty I.pool) := by
    refine ⟨by simp [empty],by simp [empty],?_,fun _ _ hp=>hp⟩
    intro s p hp
    rw [eq] at hp
    change p∈(F s).filter (·≤I.cutoff) at hp
    exact inventory p (sub s (mem_filter.mp hp).1) (mem_filter.mp hp).2
  exact ⟨w,eq,fit,assigned⟩

theorem of_graph (I : Input)
    (cut : 4111≤I.cutoff) (den : 0<I.capD)
    (smooth : ∀{L : Finset ℕ}, (∀x∈L,I.cutoff<x) →
      (∀x∈L,∃k j:ℕ,1≤k ∧ x+1=2^k*257^j) → (∏x∈L,JointClosedCut.B x)≤(I.capN:ℚ)/I.capD)
    {a e d : ℕ} {P : Finset ℕ} {F : Bool→Finset ℕ}
    (pp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (mandatory : compulsoryLabels ⊆ P)
    (sub : ∀s,F s⊆P) (dis : ∀s,Disjoint (F s) (F (!s))) (covered : ∀p∈P,∃s,p∈F s)
    (closed : ∀s p,p∈F s → ∀q∈P,q∣p+1 → q∈F s)
    (dp : 0<d) (dm : d≤524288)
    (window : ∀s,(if s then 2/ratio d-radius else ratio d-radius)<euler (F s) ∧
      euler (F s)<(if s then 2/ratio d+radius else ratio d+radius))
    (inventory : ∀p∈P,p≤I.cutoff → ∃l∈I.pool,l.value=p)
    (children : ℕ→List ℕ)
    (edge_prime : ∀p,∀q∈children p,q.Prime ∧ q≠2 ∧ q≠257 ∧ q≤p ∧ q∣p+1)
    (ancestors : ∀ {X : Finset ℕ}, (∀p∈X,p∈I.pool.map Label.value) →
      (∀p∈X,∀c∈children p,c∈X) →
      ∀ {v : ℕ} {l : Label}, l∈I.pool → l.value∈X → (I.above.get v).testBit l.index=true → v∈X)
    (conflicts : ∀ {X Y : Finset ℕ}, (∀p∈Y,p∈I.pool.map Label.value) →
      (∀p∈Y,∀c∈children p,c∈Y) →
      (∀v∈X,∀p∈Y,∀c∈children v,c∈children p → v=p) →
      ∀ {v : ℕ} {l : Label},l∈I.pool → v∈X → l.value∈Y → (I.clash.get v).testBit l.index=true → False)
    : Realized I F d := by
  let X (s : Bool) := (F s).filter (·≤I.cutoff)
  have listed (s : Bool) (p : Nat) (hp : p∈X s) : p∈I.pool.map Label.value :=
    List.mem_map.mpr (inventory p (sub s (mem_filter.mp hp).1) (mem_filter.mp hp).2)
  have ordinary : ∀p∈P,p.Prime ∧ p≠2 := fun p hp=>⟨(pp p hp).1,(pp p hp).2.1⟩
  have mark (q : ℕ) (pr : q.Prime) (dv : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp (pr.dvd_of_dvd_pow dv))
  obtain ⟨shift,_,uniq,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts ordinary mark bal
  have down (s : Bool) : ∀p∈X s,∀c∈children p,c∈X s := by
    intro p hp c hc
    obtain ⟨pf,b⟩ := mem_filter.mp hp
    obtain ⟨pr,c2,c257,le,dv⟩ := edge_prime p c hc
    exact mem_filter.mpr ⟨closed s p pf c (shift c pr c2 (by simpa using c257) p (sub s pf) dv) dv,le.trans b⟩
  have unique (s t : Bool) :
      ∀v∈X s,∀p∈X t,∀c∈children v,c∈children p → v=p := by
    intro v hv p hp c cv cp
    obtain ⟨pr,c2,cz,_,hd⟩ := edge_prime v c cv
    exact uniq c pr c2 (by simpa using cz) v (sub s (mem_filter.mp hv).1)
      p (sub t (mem_filter.mp hp).1) hd (edge_prime p c cp).2.2.2.2
  exact of_balance I cut den smooth pp bal mandatory sub dis covered closed dp dm window inventory
    (fun s v l hl hbit hp=>ancestors (listed s) (down s) hl hp hbit)
    (fun s t v l hl hit hv hp=>conflicts (listed t) (down t) (unique s t) hl hv hp hit)

#print axioms of_graph
end K19Middle.PhysicalGraph
