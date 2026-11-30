import K19ValueIndex
import K19SparsePivot
namespace K19SparsePool
open K19Middle JointListKernel K19Middle.Bits K19Middle.Eager K19Middle.Memo

def upper (t base m : Nat) : Tree→Nat
  | .leaf ls => upperN t base (ls.filter fun l=>m.testBit l.index)
  | .fork mask left right =>
    if m &&& mask=0 then base else upper t (upper t base m right) m left

private theorem upper_append (t acc : Nat) (left right : List Label) :
    upperN t acc (left++right)=upperN t (upperN t acc right) left := by
  induction left with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,upperN,ih]

theorem upper_eq (t base m depth : Nat) (ls : List Label) :
    upper t base m (build depth ls)=upperN t base (ls.filter fun l=>m.testBit l.index) := by
  induction depth generalizing ls base with
  | zero => rfl
  | succ d ih =>
    simp only [build,upper]
    split
    next zero =>
      have none : (ls.filter fun l=>m.testBit l.index)=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro l mem
        have h := congrArg (fun n : Nat=>n.testBit l.index) zero
        simpa [Nat.testBit_and,covered_bit mem] using h
      rw [none]; rfl
    next =>
      rw [ih,ih,←upper_append,←List.filter_append,List.take_append_drop]

def cached (tree : Tree) (I : Input) (k : Nat) (m : Cache) : Nat×Cache :=
  match m[k]? with
  | some v => (v,m)
  | none =>
    let v := upper I.cutoff (bump scale I.capN I.capD) k tree
    (v,m.insert k v)

theorem cached_eq (d : Nat) (I : Input) (k : Nat) (m : Cache) :
    cached (build d I.pool) I k m=fetch I k m := by
  cases h : m[k]? <;> simp only [cached,fetch,h,upper_eq,bound,poolOf]

def leaf (tree : Tree) (tab : ValueIndex.Table) (I : Input) (ks : Keys) (x : Snapshot) (m : Cache) :=
  if ValueIndex.collisionAt tab x.must0 x.may0 || ValueIndex.collisionAt tab x.must1 x.may1 then (true,m) else
    let a := cached tree I x.may0 m
    let b := cached tree I x.may1 a.2
    (ks.reject ⟨productPair x.must0,productPair x.must1,a.1,b.1⟩,b.2)

theorem leaf_eq (d : Nat) (I : Input) (ks : Keys) (x : Snapshot) (m : Cache) :
    leaf (build d I.pool) (ValueIndex.build I.pool) I ks x m=measureLeaf I ks x m := by
  have h0 := ValueIndex.collision_eq I x.toBits false
  have h1 := ValueIndex.collision_eq I x.toBits true
  change ValueIndex.collisionAt _ x.must0 x.may0=_ at h0
  change ValueIndex.collisionAt _ x.must1 x.may1=_ at h1
  simp only [leaf,measureLeaf,h0,h1,cached_eq]

#print axioms leaf_eq
end K19SparsePool
