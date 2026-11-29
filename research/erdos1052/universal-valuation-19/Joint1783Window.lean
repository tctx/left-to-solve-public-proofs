import JointListEulerLink
import JointListArithmetic
import JointListed1783
import JointOuterBalanceCases
import JointListReplay

/-! Eliminate every surviving index of the 1783 branch from its integer balance. -/
namespace JointSearch.Arm1783
open Finset JointOuterInventory JointListKernel
set_option maxHeartbeats 0
set_option maxRecDepth 80000

private theorem chains : ∀g∈groups,linked g=true := by decide +kernel
private theorem inside : ∀g∈groups,∀p∈g,p∈mandatoryCore .present1783 ∧ p≤5000 := by decide +kernel

private theorem widenIndex44 (s : Bool) :
    ((Case1783.input44.low s : ℕ):ℚ)/windowscale ≤ (if s then 2/ratio 44-radius else ratio 44-radius) ∧
    (if s then 2/ratio 44+radius else ratio 44+radius) ≤ ((Case1783.input44.high s : ℕ):ℚ)/windowscale := by
  unfold ratio
  rw [normalize_log (by decide : 44≤1024)]
  cases s <;> decide +kernel

private theorem widenIndex320 (s : Bool) :
    ((Case1783.input320.low s : ℕ):ℚ)/windowscale ≤ (if s then 2/ratio 320-radius else ratio 320-radius) ∧
    (if s then 2/ratio 320+radius else ratio 320+radius) ≤ ((Case1783.input320.high s : ℕ):ℚ)/windowscale := by
  unfold ratio
  rw [normalize_log (by decide : 320≤1024)]
  cases s <;> decide +kernel

private theorem widenIndex364 (s : Bool) :
    ((Case1783.input364.low s : ℕ):ℚ)/windowscale ≤ (if s then 2/ratio 364-radius else ratio 364-radius) ∧
    (if s then 2/ratio 364+radius else ratio 364+radius) ≤ ((Case1783.input364.high s : ℕ):ℚ)/windowscale := by
  unfold ratio
  rw [normalize_log (by decide : 364≤1024)]
  cases s <;> decide +kernel

private theorem widenIndex569 (s : Bool) :
    ((Case1783.input569.low s : ℕ):ℚ)/windowscale ≤ (if s then 2/ratio 569-radius else ratio 569-radius) ∧
    (if s then 2/ratio 569+radius else ratio 569+radius) ≤ ((Case1783.input569.high s : ℕ):ℚ)/windowscale := by
  unfold ratio
  rw [normalize_log (by decide : 569≤1024)]
  cases s <;> decide +kernel

private theorem widenIndex845 (s : Bool) :
    ((Case1783.input845.low s : ℕ):ℚ)/windowscale ≤ (if s then 2/ratio 845-radius else ratio 845-radius) ∧
    (if s then 2/ratio 845+radius else ratio 845+radius) ≤ ((Case1783.input845.high s : ℕ):ℚ)/windowscale := by
  unfold ratio
  rw [normalize_log (by decide : 845≤1024)]
  cases s <;> decide +kernel

private theorem widenIndex889 (s : Bool) :
    ((Case1783.input889.low s : ℕ):ℚ)/windowscale ≤ (if s then 2/ratio 889-radius else ratio 889-radius) ∧
    (if s then 2/ratio 889+radius else ratio 889+radius) ≤ ((Case1783.input889.high s : ℕ):ℚ)/windowscale := by
  unfold ratio
  rw [normalize_log (by decide : 889≤1024)]
  cases s <;> decide +kernel

private theorem widenIndex933 (s : Bool) :
    ((Case1783.input933.low s : ℕ):ℚ)/windowscale ≤ (if s then 2/ratio 933-radius else ratio 933-radius) ∧
    (if s then 2/ratio 933+radius else ratio 933+radius) ≤ ((Case1783.input933.high s : ℕ):ℚ)/windowscale := by
  unfold ratio
  rw [normalize_log (by decide : 933≤1024)]
  cases s <;> decide +kernel

theorem no_integer_window {a e : ℕ} {P : Finset ℕ} (pp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (mandatory : mandatoryCore .present1783⊆P) : ¬RepeatedSource257.HasLayerTenWindow P := by
  intro h
  obtain ⟨T,_,disj,all,closed,edge,D,dl,du,window⟩ := orient_window h (fun p hp=>(pp p hp).1.pos)
  let F := fibreSide P T
  let X (t : ℕ) (s : Bool) := (F s).filter (·≤t)
  have assign (t : ℕ) (ht : 5000≤t) : ∀g∈groups,∃s,∀p∈g,p∈X t s := by
    intro g hg
    exact component_assignment t (chains g hg) (fun p hp=>⟨mandatory (inside g hg p hp).1,
      (inside g hg p hp).2.trans ht⟩) edge
  have af : ∀g∈groups,∃s,∀p∈g,p∈F s := by
    intro g hg
    obtain ⟨s,hs⟩ := assign 5000 le_rfl g hg
    exact ⟨s,fun p hp=>(mem_filter.mp (hs p hp)).1⟩
  have ds := candidates dl du (plausible_of_assignment groups mass_rows af (window false).2 (window true).2)
  simp only [remaining,JointNatScreen.rem1783,List.mem_cons,List.not_mem_nil,or_false] at ds
  have inventory (t : ℕ) (ht : t≤(data .present1783).T) : ∀p∈P,p≤t → p∈cutPool t := by
    simpa only [cutPool,pool_eq,atCut] using balance_coverage .present1783 pp bal mandatory ht
  have ordinary : ∀p∈P,p.Prime ∧ p≠2 := fun p hp=>⟨(pp p hp).1,(pp p hp).2.1⟩
  have core (q : ℕ) (pr : q.Prime) (dv : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp (pr.dvd_of_dvd_pow dv))
  obtain ⟨shift,_,uniq,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts ordinary core bal
  have down (t : ℕ) (s : Bool) : ∀p∈X t s,∀c∈arcs.get p,c∈X t s := by
    intro p hp q hq
    obtain ⟨pf,cut⟩ := mem_filter.mp hp
    obtain ⟨pr,q2,q257,small,dv⟩ := edge_prime p q hq
    have qp := shift q pr q2 (by simpa using q257) p (all s pf) dv
    exact mem_filter.mpr ⟨closed s p pf q qp dv,small.trans cut⟩
  have unique (t : ℕ) (s r : Bool) : ∀v∈X t s,∀p∈X t r,∀c∈arcs.get v,c∈arcs.get p → v=p := by
    intro v hv p hp c hc hd
    obtain ⟨pr,c2,cz,_,cv⟩ := edge_prime v c hc
    exact uniq c pr c2 (by simpa using cz) v (all s (mem_filter.mp hv).1) p
      (all r (mem_filter.mp hp).1) cv (edge_prime p c hd).2.2.2.2
  have listed100000000 : ∀p∈P,p≤100000000 → p∈Case1783.pool100000000.map Label.value := by
    rw [JointListed1783.projected100000000]
    exact inventory 100000000 (by decide)
  have ls100000000 (s : Bool) : ∀p∈X 100000000 s,p∈Case1783.pool100000000.map Label.value :=
    fun p hp=>listed100000000 p (all s (mem_filter.mp hp).1) (mem_filter.mp hp).2
  have listed10000000000000 : ∀p∈P,p≤10000000000000 → p∈Case1783.pool10000000000000.map Label.value := by
    rw [JointListed1783.projected10000000000000]
    exact inventory 10000000000000 (by decide)
  have ls10000000000000 (s : Bool) : ∀p∈X 10000000000000 s,p∈Case1783.pool10000000000000.map Label.value :=
    fun p hp=>listed10000000000000 p (all s (mem_filter.mp hp).1) (mem_filter.mp hp).2
  rcases ds with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply ListEuler.reject (I:=Case1783.input44) ordinary bal all disj closed (by decide) (by decide)
      JointClosedCut.smooth_100000000 _ groups Case1783.trace44 Case1783.accepted44
      (assign 100000000 (by decide)) (fun p hp le=>List.mem_map.mp (listed100000000 p hp le)) _ _
      JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ (by decide) (by decide) U)
    · intro s
      exact ⟨(widenIndex44 s).1.trans_lt (window s).1,(window s).2.trans_le (widenIndex44 s).2⟩
    · intro s v l hl hit here
      exact JointListed1783.above100000000_sound (ls100000000 s) (down 100000000 s) hl here hit
    · intro s r v l hl hit hv hp
      exact JointListed1783.clash100000000_sound (ls100000000 r) (down 100000000 r) (unique 100000000 s r) hl hv hp hit
  · apply ListEuler.reject (I:=Case1783.input320) ordinary bal all disj closed (by decide) (by decide)
      JointClosedCut.smooth_100000000 _ groups Case1783.trace320 Case1783.accepted320
      (assign 100000000 (by decide)) (fun p hp le=>List.mem_map.mp (listed100000000 p hp le)) _ _
      JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ (by decide) (by decide) U)
    · intro s
      exact ⟨(widenIndex320 s).1.trans_lt (window s).1,(window s).2.trans_le (widenIndex320 s).2⟩
    · intro s v l hl hit here
      exact JointListed1783.above100000000_sound (ls100000000 s) (down 100000000 s) hl here hit
    · intro s r v l hl hit hv hp
      exact JointListed1783.clash100000000_sound (ls100000000 r) (down 100000000 r) (unique 100000000 s r) hl hv hp hit
  · apply ListEuler.reject (I:=Case1783.input364) ordinary bal all disj closed (by decide) (by decide)
      JointClosedCut.smooth_100000000 _ groups Case1783.trace364 Case1783.accepted364
      (assign 100000000 (by decide)) (fun p hp le=>List.mem_map.mp (listed100000000 p hp le)) _ _
      JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ (by decide) (by decide) U)
    · intro s
      exact ⟨(widenIndex364 s).1.trans_lt (window s).1,(window s).2.trans_le (widenIndex364 s).2⟩
    · intro s v l hl hit here
      exact JointListed1783.above100000000_sound (ls100000000 s) (down 100000000 s) hl here hit
    · intro s r v l hl hit hv hp
      exact JointListed1783.clash100000000_sound (ls100000000 r) (down 100000000 r) (unique 100000000 s r) hl hv hp hit
  · apply ListEuler.reject (I:=Case1783.input569) ordinary bal all disj closed (by decide) (by decide)
      JointClosedCut.smooth_100000000 _ groups Case1783.trace569 Case1783.accepted569
      (assign 100000000 (by decide)) (fun p hp le=>List.mem_map.mp (listed100000000 p hp le)) _ _
      JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ (by decide) (by decide) U)
    · intro s
      exact ⟨(widenIndex569 s).1.trans_lt (window s).1,(window s).2.trans_le (widenIndex569 s).2⟩
    · intro s v l hl hit here
      exact JointListed1783.above100000000_sound (ls100000000 s) (down 100000000 s) hl here hit
    · intro s r v l hl hit hv hp
      exact JointListed1783.clash100000000_sound (ls100000000 r) (down 100000000 r) (unique 100000000 s r) hl hv hp hit
  · apply ListEuler.reject (I:=Case1783.input845) ordinary bal all disj closed (by decide) (by decide)
      JointClosedCut.smooth_10000000000000 _ groups Case1783.trace845 Case1783.accepted845
      (assign 10000000000000 (by decide)) (fun p hp le=>List.mem_map.mp (listed10000000000000 p hp le)) _ _
      JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ (by decide) (by decide) U)
    · intro s
      exact ⟨(widenIndex845 s).1.trans_lt (window s).1,(window s).2.trans_le (widenIndex845 s).2⟩
    · intro s v l hl hit here
      exact JointListed1783.above10000000000000_sound (ls10000000000000 s) (down 10000000000000 s) hl here hit
    · intro s r v l hl hit hv hp
      exact JointListed1783.clash10000000000000_sound (ls10000000000000 r) (down 10000000000000 r) (unique 10000000000000 s r) hl hv hp hit
  · apply ListEuler.reject (I:=Case1783.input889) ordinary bal all disj closed (by decide) (by decide)
      JointClosedCut.smooth_100000000 _ groups Case1783.trace889 Case1783.accepted889
      (assign 100000000 (by decide)) (fun p hp le=>List.mem_map.mp (listed100000000 p hp le)) _ _
      JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ (by decide) (by decide) U)
    · intro s
      exact ⟨(widenIndex889 s).1.trans_lt (window s).1,(window s).2.trans_le (widenIndex889 s).2⟩
    · intro s v l hl hit here
      exact JointListed1783.above100000000_sound (ls100000000 s) (down 100000000 s) hl here hit
    · intro s r v l hl hit hv hp
      exact JointListed1783.clash100000000_sound (ls100000000 r) (down 100000000 r) (unique 100000000 s r) hl hv hp hit
  · apply ListEuler.reject (I:=Case1783.input933) ordinary bal all disj closed (by decide) (by decide)
      JointClosedCut.smooth_100000000 _ groups Case1783.trace933 Case1783.accepted933
      (assign 100000000 (by decide)) (fun p hp le=>List.mem_map.mp (listed100000000 p hp le)) _ _
      JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ (by decide) (by decide) U)
    · intro s
      exact ⟨(widenIndex933 s).1.trans_lt (window s).1,(window s).2.trans_le (widenIndex933 s).2⟩
    · intro s v l hl hit here
      exact JointListed1783.above100000000_sound (ls100000000 s) (down 100000000 s) hl here hit
    · intro s r v l hl hit hv hp
      exact JointListed1783.clash100000000_sound (ls100000000 r) (down 100000000 r) (unique 100000000 s r) hl hv hp hit
#print axioms no_integer_window
end JointSearch.Arm1783
