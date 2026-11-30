import K19WholeTraceSound
import K19PhysicalPlacement

/-! Reuse the original placement proofs alongside traces with whole-product cuts. -/
namespace K19WholeTrace
open JointListKernel K19Middle K19Middle.Bits K19Middle.Eager K19Middle.Fragments

private theorem run_at (I : Input) (k : Nat) (ks : Keys) (tree : K19Coefficient.Tree)
    (idx : IndexedCollision.Index) (x : Snapshot) (tr : Trace) :
    run (atKey I k) ks tree idx x tr = run I ks tree idx x tr := by
  induction tr generalizing x with
  | close | invalid | lower | upper => rfl
  | split v a b c ia ib ic =>
    change (_ && _ && _) = (_ && _ && _)
    rw [ia,ib,ic]
    rfl

def root (I : Input) (a b c d : Bool) :=
  placed I [[3,5,19],[7,223,1783],[31,991],[4111]] [a,b,c,d]

theorem mixed_placements {I : Input} {ks : Keys} {k : Nat}
    (W : Realization (atKey I k)) (total : Total W) (start : Fits W (empty I.pool))
    (assigned : ∀g∈[[3,5,19],[7,223,1783],[31,991],[4111]],∃s,∀p∈g,p∈W.X s)
    (shape : K19Coefficient.Shape) (idx : IndexedCollision.Index)
    (pool : K19Coefficient.items shape=I.pool) (table : IndexedCollision.agrees idx I.pool=true)
    (ht : 2≤I.cutoff) (den : 0<I.capD) (more : I.capD≤I.capN)
    (cert : ∀a b c d, Closed I ks (root I a b c d) ∨
      ∃tr, run I ks (K19Coefficient.annotate I.cutoff shape) idx (root I a b c d) tr=true) :
    ks.has k≠true := by
  intro has
  obtain ⟨a,b,c,d,fit⟩ := actual_placement W _ _ _ _ start assigned
  change Fits W (toState (atKey I k) (root I a b c d).toBits) at fit
  rcases cert a b c d with ⟨tr,old⟩|⟨tr,newTrace⟩
  · exact K19Middle.verify_false W (fun _=>rfl) (fun _=>rfl) has tr fit
      ((verify_at I k ks _ tr).trans old)
  · exact excludes W total (fun _=>rfl) (fun _=>rfl) has shape idx pool table ht den more
      tr _ fit ((run_at I k ks _ idx _ tr).trans newTrace)

#print axioms mixed_placements
end K19WholeTrace
