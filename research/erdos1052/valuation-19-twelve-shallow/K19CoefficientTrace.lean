import K19CoefficientCut
import K19TaggedNoHash
namespace K19Coefficient
open JointListKernel K19Middle K19Middle.Bits K19Middle.Eager K19Middle.Fragments

def replay (I : Input) (ks : Keys) (t : Tree) (pool : K19SparsePool.Tree) (x : Snapshot) : K19Middle.Trace → Bool
  | .close => close I t ks x
  | .invalid b => TaggedList.replay pool I ks x (.invalid b)
  | .split v a b c =>
    replay I ks t pool (next I x v none) a &&
    replay I ks t pool (next I x v (some false)) b &&
    replay I ks t pool (next I x v (some true)) c

theorem certificate (I : Input) (ks : Keys) (s : Shape) (depth : Nat)
    (same : items s=I.pool) (ht : 2≤I.cutoff) (pos : 0<I.capD) (more : I.capD≤I.capN)
    (x : Snapshot) (tr : K19Middle.Trace)
    (ok : replay I ks (annotate I.cutoff s) (K19SparsePool.build depth I.pool) x tr=true) : Closed I ks x := by
  induction tr generalizing x with
  | close => exact closed I s ks x same ht pos more ok
  | invalid b => exact TaggedList.closed depth I ks x (.invalid b) ok
  | split v a b c ia ib ic =>
    obtain ⟨⟨ha,hb⟩,hc⟩ := (by simpa only [replay,Bool.and_eq_true] using ok :
      (_ ∧ _) ∧ _)
    exact branch I ks x v (ia _ ha) (ib _ hb) (ic _ hc)
#print axioms certificate
end K19Coefficient
