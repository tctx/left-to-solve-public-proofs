import K19RangeReject
import K19ShallowGeneral
import K19Physical
namespace Official1783Nineteen
open Finset JointSearch JointListKernel JointOuterInventory
open private K19ShallowGeneral.groups_ok from K19ShallowGeneral

theorem range_reject {I : Input} {a e d : ℕ} {P T : Finset ℕ}
    (act : Physical P T a e d) (large : 5000≤I.cutoff) (den : 0<I.capD)
    (smooth : ∀{L : Finset ℕ}, (∀p∈L,I.cutoff<p) →
      (∀p∈L,∃k j:ℕ,1≤k ∧ p+1=2^k*257^j) → (∏p∈L,JointClosedCut.B p)≤(I.capN:ℚ)/I.capD)
    (listed : ∀p∈P,p≤I.cutoff → p∈I.pool.map Label.value)
    (children : ℕ→List ℕ)
    (edges : ∀p,∀q∈children p,q.Prime ∧ q≠2 ∧ q≠257 ∧ q≤p ∧ q∣p+1)
    (above_sound : ∀{X : Finset ℕ}, (∀p∈X,p∈I.pool.map Label.value) →
      (∀p∈X,∀c∈children p,c∈X) → ∀{v : ℕ} {l : Label}, l∈I.pool → l.value∈X →
      (I.above.get v).testBit l.index=true → v∈X)
    (clash_sound : ∀{X Y : Finset ℕ}, (∀p∈Y,p∈I.pool.map Label.value) →
      (∀p∈Y,∀c∈children p,c∈Y) → (∀v∈X,∀p∈Y,∀c∈children v,c∈children p → v=p) →
      ∀{v : ℕ} {l : Label},l∈I.pool → v∈X → l.value∈Y → (I.clash.get v).testBit l.index=true → False)
    (rounded : K19ShallowGeneral.good d I.low I.high=true) (rows : Bool → ℕ → Option (List ℕ × List ℕ))
    (tree : K19SelfRangeKernel.Tree)
    (outer : ∀s i row,rows s i=some row → ∀(F : Finset ℕ), F⊆P →
      (∀p∈F,∀q∈P,q∣p+1 → q∈F) →
      ((I.low s:ℚ)/windowscale < euler F ∧ euler F < (I.high s:ℚ)/windowscale) →
      row.1.toFinset ⊆ F.filter (·≤I.cutoff) ∧ F.filter (·≤I.cutoff) ⊆ row.2.toFinset → False)
    (accepted : K19SelfRangeKernel.check children rows (K19Mixed.rootVerify I) I (empty I.pool) K19FrozenPrefix.groups tree=true) : False := by
  have pr := act.primes
  have bal := act.balance
  have mandatory := act.required
  have incl := act.subset
  have closure := act.closure
  have near := act.near
  have ht : 2≤I.cutoff := by omega
  let F := fibreSide P T
  let X (s : Bool) := (F s).filter (·≤I.cutoff)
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
  have down (s : Bool) : ∀p∈X s,∀c∈children p,c∈X s := by
    intro p hp q hq
    obtain ⟨pf,cut⟩ := mem_filter.mp hp
    obtain ⟨pq,q2,q257,small,dv⟩ := edges p q hq
    have qp := shift q pq q2 (by simpa using q257) p (all s pf) dv
    exact mem_filter.mpr ⟨closed s p pf q qp dv,small.trans cut⟩
  have unique (s r : Bool) :
      ∀v∈X s,∀p∈X r,∀c∈children v,c∈children p → v=p := by
    intro v hv p hp c hc hd
    obtain ⟨pc,c2,cz,_,cv⟩ := edges v c hc
    exact uniq c pc c2 (by simpa using cz) v (all s (mem_filter.mp hv).1) p
      (all r (mem_filter.mp hp).1) cv (edges p c hd).2.2.2.2
  have inside (s : Bool) : ∀p∈X s,p∈I.pool.map Label.value :=
    fun p hp=>listed p (all s (mem_filter.mp hp).1) (mem_filter.mp hp).2
  have window (s : Bool) : (I.low s:ℚ)/windowscale < euler (F s) ∧ euler (F s) < (I.high s:ℚ)/windowscale :=
    ⟨(K19ShallowGeneral.widen rounded s).1.trans_lt (near s).1,(near s).2.trans_le (K19ShallowGeneral.widen rounded s).2⟩
  apply ListEuler.rangeReject (I:=I) ordinary bal all disj closed ht den
    smooth window K19FrozenPrefix.groups children rows tree down unique (fun s i r hr=>outer s i r hr (F s) (all s) (closed s) (window s)) accepted _ _ _ _
    JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ ht den U)
  · intro g hg
    exact component_assignment (I.cutoff) (K19ShallowGeneral.groups_ok g hg).1 (fun p hp=>⟨mandatory ((K19ShallowGeneral.groups_ok g hg).2 p hp).1,
      ((K19ShallowGeneral.groups_ok g hg).2 p hp).2.trans large⟩) closure
  · intro p hp le
    exact List.mem_map.mp (listed p hp le)
  · intro s v l hl hit here
    exact above_sound (inside s) (down s) hl here hit
  · intro s r v l hl hit hv hp
    exact clash_sound (inside r) (down r) (unique s r) hl hv hp hit
#print axioms range_reject
end Official1783Nineteen
