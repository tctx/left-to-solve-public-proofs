import K19SparseMass
import K19MiddleFragments
namespace K19SparsePool
open JointListKernel K19Middle K19Middle.Bits K19Middle.Eager K19Middle.Memo

def finish (tree : Tree) (tab : ValueIndex.Table) (I : Input) (ks : Keys)
    (x : Snapshot) (pos : Nat) (m : Cache) : Result :=
  let a:=leaf tree tab I ks x m
  ⟨a.1,pos+1,a.2⟩

def run (tree : Tree) (tab : ValueIndex.Table) (I : Input) (ks : Keys) (wire : Array Nat) :
    Nat→Nat→Snapshot→Cache→Result
  | 0,pos,x,m => finish tree tab I ks x pos m
  | fuel+1,pos,x,m =>
    if Shape.splitAt wire pos then
      let p:=pivot tree x.toBits
      let a:=run tree tab I ks wire fuel (pos+1) (store (absentB I x.toBits p)) m
      let b:=run tree tab I ks wire fuel a.pos (store (selectB I x.toBits false p)) a.mem
      let c:=run tree tab I ks wire fuel b.pos (store (selectB I x.toBits true p)) b.mem
      ⟨a.passed && b.passed && c.passed,c.pos,c.mem⟩
    else finish tree tab I ks x pos m

theorem run_eq (d : Nat) (I : Input) (ks : Keys) (wire : Array Nat) (fuel pos : Nat) (x : Snapshot) (m : Cache) :
    run (build d I.pool) (ValueIndex.build I.pool) I ks wire fuel pos x m=Memo.run I ks wire fuel pos x m := by
  induction fuel generalizing pos x m with
  | zero => simp only [run,Memo.run,finish,endAt,leaf_eq]
  | succ fuel ih => simp only [run,Memo.run,finish,endAt,pivot_eq,ih,leaf_eq]

theorem closed (d : Nat) (I : Input) (ks : Keys) (x : Snapshot) (wire : Array Nat) (fuel pos : Nat)
    (ok : (run (build d I.pool) (ValueIndex.build I.pool) I ks wire fuel pos x ∅).passed=true) :
    Fragments.Closed I ks x := Fragments.solved _ _ _ _ _ _ (run_eq d I ks wire fuel pos x ∅ ▸ ok)
#print axioms closed
end K19SparsePool
