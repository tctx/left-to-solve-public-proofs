import K19KernelTrie
import K19Mixed

/-! Cache upper masses by the allowed bitset and use value-indexed collision
tests. These operations share the checked evaluator used for the middle cuts. -/
namespace K19PureResidual
open JointListKernel K19Middle K19Middle.Bits K19Middle.Eager K19PureMemo
open K19SparsePool (Tree)
def forbid (I : Input) (s : Bool) (x : BState) (p : Nat) : BState :=
  ⟨x.required,fun t=>if t=s then dropBits (x.allowed t) (I.above.get p) else x.allowed t⟩

theorem forbid_eq (I : Input) (s : Bool) (x : BState) (p : Nat) :
    toState I (forbid I s x p)=ban I (toState I x) s p := by
  unfold toState forbid ban
  congr;funext t;by_cases eq:t=s <;> simp [eq,pool_drop]

def run (tree : Tree) (map : K19TrieValue.Table) (I : Input) (x : Snapshot) (m : Cache) :
    JointListKernel.Trace → Bool × Cache
 | .collision s=>(K19TrieValue.collisionAt map (x.toBits.required s) (x.toBits.allowed s),m)
 | .tooLarge s=>(highHit (I.high s) (x.toBits.required s),m)
 | .tooSmall s=>
   let z:=K19PureMemo.cached tree I (x.toBits.allowed s) m
   (decide (z.1*windowscale≤I.low s*scale) ||
      K19Mixed.rootLowHit I (I.low s) (x.toBits.required s) (poolOf I (x.toBits.allowed s)),z.2)
 | .excludeOne s v k=>
   let y:=run tree map I (store (forbid I s x.toBits v)) m k
   (highHit (I.high s) ((x.toBits.required s).insert v) && y.1,y.2)
 | .split v a b c=>
   let ra:=run tree map I (store (absentB I x.toBits v)) m a
   let rb:=run tree map I (store (selectB I x.toBits false v)) ra.2 b
   let rc:=run tree map I (store (selectB I x.toBits true v)) rb.2 c
   (ra.1 && rb.1 && rc.1,rc.2)

theorem run_sound (I : Input) (d : Nat) (x : Snapshot) (m : Cache) (k : JointListKernel.Trace)
    (good : Good I m) :
    let z:=run (K19SparsePool.build d I.pool) (K19TrieValue.build I.pool) I x m k
    z.1=K19Mixed.rootVerify I (toState I x.toBits) k ∧ Good I z.2 := by
  induction k generalizing x m with
  | collision s => exact ⟨K19TrieValue.collision_eq I x.toBits s,good⟩
  | tooLarge s => exact ⟨rfl,good⟩
  | tooSmall s =>
    have one:=K19PureMemo.cached_sound d I (x.toBits.allowed s) good
    simp only [run,one.1,one.2,and_true,K19Mixed.rootVerify]
    rfl
  | excludeOne s v k ih =>
    have z:=ih (store (forbid I s x.toBits v)) m good
    simp only [run,K19Mixed.rootVerify,z.1,z.2,restore,forbid_eq,and_true]
    rfl
  | split v a b c ia ib ic =>
    let runAt := run (K19SparsePool.build d I.pool) (K19TrieValue.build I.pool) I
    let x0:=store (absentB I x.toBits v)
    let x1:=store (selectB I x.toBits false v)
    let x2:=store (selectB I x.toBits true v)
    let za:=runAt x0 m a
    let zb:=runAt x1 za.2 b
    let zc:=runAt x2 zb.2 c
    have ha:=ia x0 m good
    have hb:=ib x1 za.2 ha.2
    have hc:=ic x2 zb.2 hb.2
    change (za.1 && zb.1 && zc.1)=_ ∧ Good I zc.2
    refine ⟨?_,hc.2⟩
    rw [show za.1=_ from ha.1,show zb.1=_ from hb.1,show zc.1=_ from hc.1]
    simp only [x0,x1,x2,restore,absent_eq,select_eq,K19Mixed.rootVerify]

def cover (tree : Tree) (map : K19TrieValue.Table) (I : Input) (x : Snapshot) (m : Cache)
    (gs : List (List Nat)) : JointListKernel.Cover → Bool × Cache
 | .close k=>run tree map I x m k
 | .next a b=>match gs with
   | []=>(false,m)
   | g::rest=>
     let l:=cover tree map I (store (clusterB I false x.toBits g)) m rest a
     let r:=cover tree map I (store (clusterB I true x.toBits g)) l.2 rest b
     (l.1 && r.1,r.2)

theorem cover_sound (I : Input) (d : Nat) (x : Snapshot) (m : Cache) (gs : List (List Nat))
    (k : JointListKernel.Cover) (good : Good I m) :
    let z:=cover (K19SparsePool.build d I.pool) (K19TrieValue.build I.pool) I x m gs k
    z.1=K19Mixed.rootCover I (toState I x.toBits) gs k ∧ Good I z.2 := by
  induction k generalizing x m gs with
  | close k => simpa only [cover,K19Mixed.rootCover] using run_sound I d x m k good
  | next l r il ir =>
    cases gs with
    | nil => exact ⟨rfl,good⟩
    | cons g gs =>
      let coverAt:=cover (K19SparsePool.build d I.pool) (K19TrieValue.build I.pool) I
      let x0:=store (clusterB I false x.toBits g)
      let x1:=store (clusterB I true x.toBits g)
      let zl:=coverAt x0 m gs l
      let zr:=coverAt x1 zl.2 gs r
      have hl:=il x0 m gs good
      have hr:=ir x1 zl.2 gs hl.2
      change (zl.1 && zr.1)=_ ∧ Good I zr.2
      refine ⟨?_,hr.2⟩
      rw [show zl.1=_ from hl.1,show zr.1=_ from hr.1]
      simp only [x0,x1,restore,cluster_eq,K19Mixed.rootCover]
end K19PureResidual
#print axioms K19PureResidual.cover_sound
