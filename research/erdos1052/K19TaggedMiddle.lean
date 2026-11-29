import K19SparseMiddleRun
namespace K19Middle.Tagged
open JointListKernel Bits Eager K19SparsePool Fragments

def bounds (t : Tree) (I : Input) (ks : Keys) (x : Snapshot) :=
  let base := bump scale I.capN I.capD
  ks.reject ⟨productPair x.must0,productPair x.must1,
    upper I.cutoff base x.may0 t,upper I.cutoff base x.may1 t⟩

def replay (tree : Tree) (table : ValueIndex.Table) (I : Input) (ks : Keys) (x : Snapshot) : Trace→Bool
  | .close => bounds tree I ks x
  | .invalid s => ValueIndex.collisionAt table (x.toBits.required s) (x.toBits.allowed s)
  | .split v a b c =>
    replay tree table I ks (next I x v none) a &&
    replay tree table I ks (next I x v (some false)) b &&
    replay tree table I ks (next I x v (some true)) c

theorem replay_eq (depth : Nat) (I : Input) (ks : Keys) (x : Snapshot) (tr : Trace) :
    replay (build depth I.pool) (ValueIndex.build I.pool) I ks x tr =
      K19Middle.verify I ks (toState I x.toBits) tr := by
  induction tr generalizing x with
  | close => simp only [replay,verify,bounds,upper_eq,measure,poolOf,toState,Snapshot.toBits]; rfl
  | invalid s => exact ValueIndex.collision_eq I x.toBits s
  | split p a b c ihA ihB ihC =>
    simp only [replay,verify,ihA,ihB,ihC,next,restore,absent_eq,select_eq]

theorem closed (depth : Nat) (I : Input) (ks : Keys) (x : Snapshot) (tr : Trace)
    (ok : replay (build depth I.pool) (ValueIndex.build I.pool) I ks x tr=true) : Closed I ks x :=
  ⟨tr,replay_eq depth I ks x tr ▸ ok⟩
#print axioms closed
end K19Middle.Tagged
