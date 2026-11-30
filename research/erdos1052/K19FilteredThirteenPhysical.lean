import K19Paired13R3PackedPlacement
import K19Short13R0Placement
import K19Coeff13R1Proof
import K19Short13R2Placement
import K19Paired13R4Placement
import K19Tagged13R5Proof
import K19Short13R7Placement
import K19Short13R15Placement
import K19FilteredThirteen
import K19JoinedBulk
namespace ConcreteFiltered13
open Finset JointSearch JointListKernel K19Middle K19Middle.Frozen13
open K19Middle.Bits K19Middle.Eager K19Middle.Fragments Official1783Nineteen
open Official1783Nineteen.Shallow Frozen13RangeFilter
open private K19WholeTrace.run_at from K19WholePlacementBridge
open private Official1783Nineteen.Shallow.common from K19ShallowBoth
set_option maxHeartbeats 0
set_option maxRecDepth 70000

def Placement (a b c d : Bool) :=
  let x := rootState [a,b,c,d]
  Closed I LiteralKeys.keys13 x ∨ K19WholeTrace.Checked I LiteralKeys.keys13 Coefficient.tree Indexed.table x

theorem placements_for_ranges (a b c d : Bool) :
    Placement a b c d ∨ K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [a,b,c,d]) := by
  cases a <;> cases b <;> cases c <;> cases d
  · exact Or.inl (Or.inl Short0.placed_root)
  · exact Or.inl (Or.inl Coeff1.node0)
  · exact Or.inl (Or.inl Short2.placed_root)
  · exact Or.inl (Or.inr Paired3.placements.1)
  · exact Or.inl (Or.inr Paired4.placements.1)
  · exact Or.inl (Or.inl Tagged5.node0)
  · exact Or.inr close6
  · exact Or.inl (Or.inl Short7.placed_root)
  · exact Or.inr close8
  · exact Or.inr close9
  · exact Or.inr close10
  · exact Or.inl (Or.inr Paired4.placements.2)
  · exact Or.inl (Or.inr Paired3.placements.2)
  · exact Or.inr close13
  · exact Or.inr close14
  · exact Or.inl (Or.inl Short15.placed_root)
private theorem exclude_two_keys {I : Input} {ks ts : Keys} {k : Nat}
    (W : Realization (atKey I k)) (total : K19WholeTrace.Total W) (start : Fits W (empty I.pool))
    (assigned : ∀g∈[[3,5,19],[7,223,1783],[31,991],[4111]],∃s,∀p∈g,p∈W.X s)
    (shape : K19Coefficient.Shape) (idx : IndexedCollision.Index)
    (pool : K19Coefficient.items shape=I.pool) (table : IndexedCollision.agrees idx I.pool=true)
    (ht : 2≤I.cutoff) (den : 0<I.capD) (more : I.capD≤I.capN)
    (hit : ts.has k=true) (full : ks.has k=true)
    (cert : ∀a b c d, (Closed I ks (K19WholeTrace.root I a b c d) ∨
      K19WholeTrace.Checked I ks (K19Coefficient.annotate I.cutoff shape) idx (K19WholeTrace.root I a b c d)) ∨
      K19WholeTrace.Checked I ts (K19Coefficient.annotate I.cutoff shape) idx (K19WholeTrace.root I a b c d)) : False := by
  obtain ⟨a,b,c,d,fit⟩ := actual_placement W _ _ _ _ start assigned
  let x := K19WholeTrace.root I a b c d
  change Fits W (toState (atKey I k) x.toBits) at fit
  have forbid {keys : Keys} (yes : keys.has k=true)
      (ok : K19WholeTrace.Checked I keys (K19Coefficient.annotate I.cutoff shape) idx x) : False := by
    obtain ⟨tr,h⟩ := ok
    exact K19WholeTrace.excludes W total (fun _=>rfl) (fun _=>rfl) yes shape idx pool table ht den more tr x fit
      ((K19WholeTrace.run_at I k keys _ idx x tr).trans h)
  rcases cert a b c d with (⟨tr,ok⟩|old)|filtered
  · exact verify_false W (fun _=>rfl) (fun _=>rfl) full tr fit ((verify_at I k ks _ tr).trans ok)
  · exact forbid full old
  · exact forbid hit filtered

theorem rejects_42 : Rejects selected := by
  intro P T a e d actual selectedHit
  let k := indexKey d
  let J := atKey I k
  have hit : selected.has k = true := selectedHit
  have fullHit : LiteralKeys.keys13.has k = true := Frozen11RangeFilter.contained pick _ k hit
  have represented : PhysicalGraph.Realized I (fibreSide P T) d := by
    let act := actual
    refine shallow_realized (I:=Frozen13.I) K19MiddleRows.aboveOK K19MiddleRows.clashOK
      (by decide) (by decide) (by decide) JointClosedCut.smooth_10000000000000 ?_ ?_ ?_ ?_ act
    · exact JointListed1783.projected10000000000000
    · exact fun _ h=>Official1783Nineteen.Shallow.common ▸ h
    · exact fun _ _ h=>K19MaskProjection.hit_trim 1240 Frozen13.above (Shared.bigLabels _ h)
    · exact fun _ _ h=>K19MaskProjection.hit_trim 1240 Frozen13.clash (Shared.bigLabels _ h)
  obtain ⟨W,sides,start,assigned⟩ := represented
  have total := total_of_balance actual W sides (by change 2≤I.cutoff; decide) (by change 0<I.capD; decide) JointClosedCut.smooth_10000000000000
  apply exclude_two_keys W total start assigned Coefficient.shape Indexed.table Coefficient.labels Indexed.valid
    (by decide) (by decide) (by decide) hit fullHit
  rw [Coefficient.annotated]
  exact placements_for_ranges

#print axioms rejects_42
end ConcreteFiltered13
