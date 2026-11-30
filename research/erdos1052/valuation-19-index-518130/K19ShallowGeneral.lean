import K19FrozenPrefixData
import K19ShallowMask
import K19MixedSound
import K19FastBand
import JointOuterBalanceCases
import JointScreensAudit

/-! Common finite proof for all residuals using the 1783 support inventory up to the shallow cutoff. -/
namespace K19ShallowGeneral
open Finset JointSearch JointListKernel JointOuterInventory
open K19FrozenPrefix (pool groups)
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

abbrev tolerance : ℚ := 1/2^80
def inputAt (lo hi : Bool → ℕ) : Input :=
  ⟨pool,K19FrozenPrefix.above,K19FrozenPrefix.clash,10000000000000,9999999999999,9999999999970,lo,hi⟩
def L (d : ℕ) : ℚ := ((Mantissa257.exactBand d).lo:ℚ)/(2^160:ℕ)
def U (d : ℕ) : ℚ := ((Mantissa257.exactBand d).hi:ℚ)/(2^160:ℕ)
def good (d : ℕ) (lo hi : Bool→ℕ) : Bool :=
  decide (d<2^20 ∧ 2^160≤(Mantissa257.exactBand d).lo ∧ (Mantissa257.exactBand d).hi<2*2^160 ∧
    0<L d ∧ (lo false:ℚ)/windowscale≤L d-tolerance ∧ U d+tolerance≤(hi false:ℚ)/windowscale ∧
    (lo true:ℚ)/windowscale≤2/U d-tolerance ∧ 2/L d+tolerance≤(hi true:ℚ)/windowscale)

theorem widen {d : ℕ} {lo hi : Bool→ℕ} (ok : good d lo hi=true) (s : Bool) :
    (lo s:ℚ)/windowscale ≤ (if s then 2/ratio d else ratio d)-tolerance ∧
    (if s then 2/ratio d else ratio d)+tolerance ≤ (hi s:ℚ)/windowscale := by
  obtain ⟨dd,left,right,pos,l0,h0,l1,h1⟩ := of_decide_eq_true ok
  obtain ⟨low,high⟩ := Mantissa257.exact_ratio dd ⟨left,right⟩
  change L d≤ratio d at low
  change ratio d≤U d at high
  cases s with
  | false => exact ⟨l0.trans (sub_le_sub low (le_refl tolerance)),(add_le_add high (le_refl tolerance)).trans h0⟩
  | true =>
    have invl : 2/U d≤2/ratio d := div_le_div_of_nonneg_left (by norm_num) (pos.trans_le low) high
    have invh : 2/ratio d≤2/L d := div_le_div_of_nonneg_left (by norm_num) pos low
    exact ⟨l1.trans (sub_le_sub invl (le_refl tolerance)),(add_le_add invh (le_refl tolerance)).trans h1⟩
#print axioms widen

private theorem groups_ok : ∀g∈groups, linked g=true ∧ ∀p∈g,p∈mandatoryCore .present1783 ∧ p≤5000 :=
  by decide +kernel

theorem reject_at {a e d : ℕ} {lo hi : Bool→ℕ} {tree : Cover}
    (accepted : K19BitSearch.cover (inputAt lo hi) K19BitSearch.initial groups tree=true)
    (rounded : good d lo hi=true) {P T : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (mandatory : mandatoryCore .present1783⊆P) (incl : T⊆P)
    (closure : ∀p∈P,∀q∈P,q∣p+1 → (p∈T ↔ q∈T))
    (near : ∀s, let center := if s then 2/ratio d else ratio d
                center-tolerance < euler (fibreSide P T s) ∧
                euler (fibreSide P T s) < center+tolerance) : False := by
  let F := fibreSide P T
  let X (s : Bool) := (F s).filter (·≤10000000000000)
  have all : ∀s,F s⊆P := by
    intro s
    cases s <;> simp [F,fibreSide,sdiff_subset,incl]
  have disj : ∀s,Disjoint (F s) (F (!s)) := by
    intro s
    cases s
    · exact Finset.sdiff_disjoint
    · exact Finset.disjoint_sdiff
  have closed : ∀s p,p∈F s → ∀q∈P,q∣p+1 → q∈F s := by
    intro s p hp q hq hd
    cases s
    · exact mem_sdiff.mpr ⟨hq,fun qt=>(mem_sdiff.mp hp).2 ((closure p (mem_sdiff.mp hp).1 q hq hd).mpr qt)⟩
    · exact (closure p (incl hp) q hq hd).mp hp
  have ordinary : ∀p∈P,p.Prime ∧ p≠2 := fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩
  have core (q : ℕ) (prime : q.Prime) (dv : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq prime (by norm_num : Nat.Prime 257)).mp (prime.dvd_of_dvd_pow dv))
  obtain ⟨shift,_,uniq,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts ordinary core bal
  have down (s : Bool) : ∀p∈X s,∀c∈JointListed1783.children p,c∈X s := by
    intro p hp q hq
    obtain ⟨pf,cut⟩ := mem_filter.mp hp
    obtain ⟨pq,q2,q257,small,dv⟩ := Arm1783.edge_prime p q hq
    have qp := shift q pq q2 (by simpa using q257) p (all s pf) dv
    exact mem_filter.mpr ⟨closed s p pf q qp dv,small.trans cut⟩
  have unique (s r : Bool) :
      ∀v∈X s,∀p∈X r,∀c∈JointListed1783.children v,c∈JointListed1783.children p → v=p := by
    intro v hv p hp c hc hd
    obtain ⟨pc,c2,cz,_,cv⟩ := Arm1783.edge_prime v c hc
    exact uniq c pc c2 (by simpa using cz) v (all s (mem_filter.mp hv).1) p
      (all r (mem_filter.mp hp).1) cv (Arm1783.edge_prime p c hd).2.2.2.2
  have listed : ∀p∈P,p≤10000000000000 → p∈pool.map Label.value := by
    rw [K19ShallowMask.pool_eq,JointListed1783.projected10000000000000]
    simpa only [Arm1783.cutPool,Arm1783.pool_eq,atCut] using
      balance_coverage .present1783 pr bal mandatory (show 10000000000000≤(data .present1783).T by decide)
  have inside (s : Bool) : ∀p∈X s,p∈pool.map Label.value :=
    fun p hp=>listed p (all s (mem_filter.mp hp).1) (mem_filter.mp hp).2
  have cutLo : 2≤(inputAt lo hi).cutoff := by change 2≤(10000000000000:ℕ); decide
  have capPos : 0<(inputAt lo hi).capD := by change 0<(9999999999970:ℕ); decide
  have pass := accepted
  rw [K19BitSearch.cover_eq,K19BitSearch.initial_eq] at pass
  apply ListEuler.mixedReject (I:=inputAt lo hi) ordinary bal all disj closed cutLo capPos
    JointClosedCut.smooth_10000000000000 _ groups tree pass _ _ _ _
    JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ cutLo capPos U)
  · intro s
    exact ⟨(widen rounded s).1.trans_lt (near s).1,(near s).2.trans_le (widen rounded s).2⟩
  · intro g hg
    exact component_assignment (10000000000000) (groups_ok g hg).1 (fun p hp=>⟨mandatory ((groups_ok g hg).2 p hp).1,
      ((groups_ok g hg).2 p hp).2.trans (by decide)⟩) closure
  · intro p hp le
    exact List.mem_map.mp (listed p hp le)
  · intro s v l hl hit here
    exact K19ShallowMask.above_sound (inside s) (down s) hl here hit
  · intro s r v l hl hit hv hp
    exact K19ShallowMask.clash_sound (inside r) (down r) (unique s r) hl hv hp hit
end K19ShallowGeneral
#print axioms K19ShallowGeneral.reject_at
