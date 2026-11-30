import K19PackedPool
import K19ForwardMasks

/-! Use the factorization row indices to compute the large pruning masks. -/
namespace K19ComputedMasks
open K19PoolDecoder K19ForwardMasks JointListKernel

def ids : Nat → Nat → List Nat × Nat
  | 0,n => ([],n)
  | k+1,n =>
    let (i,s) := readVar 4 n
    let (cs,r) := ids k s
    (i::cs,r)

def rowChunk (values : Array Nat) : Nat → Nat → Array Row → Array Row
  | 0,_,a => a
  | k+1,n,a =>
    let (tag,s) := readVar 4 n
    let (cs,r) := ids (tag/512) s
    rowChunk values k r (a.push ⟨a.size,values[a.size]!,cs⟩)

def graph := chunks.foldl (fun a row=>rowChunk forest.values row.1 row.2 a) #[]
def rows := graph.toList
def labels := rows.map (fun r=>(⟨r.index,r.value⟩ : Label))

def ancestorMask (v : Nat) := build rows (above v)
def conflictMask (i : Nat) := build rows (clash (graph[i]!.value) (graph[i]!.kids))

/-- Build a lookup table from the entries used by the checked search tree. -/
inductive Requests where
  | nil
  | node (left : Requests) (key index : Nat) (right : Requests)

def Requests.materialize (f : Nat → Nat → Nat) : Requests → MaskMap
  | .nil => .nil
  | .node l k i r => .node (l.materialize f) k (f k i) (r.materialize f)

def Requests.valid (p : Nat → Nat → Prop) : Requests → Prop
  | .nil => True
  | .node l k i r => l.valid p ∧ p k i ∧ r.valid p

theorem Requests.hit {q : Requests} {f : Nat → Nat → Nat} {p : Nat → Nat → Prop}
    (ok : q.valid p) {v j : Nat} (marked : ((q.materialize f).get v).testBit j=true) :
    ∃i,p v i ∧ (f v i).testBit j=true := by
  induction q with
  | nil => simp [materialize,MaskMap.get] at marked
  | node l k i r il ir =>
    change l.valid p ∧ p k i ∧ r.valid p at ok
    simp only [materialize,MaskMap.get] at marked
    split at marked
    next => exact il ok.1 marked
    next =>
      split at marked
      next eq => subst v; exact ⟨i,ok.2.1,marked⟩
      next => exact ir ok.2.2 marked

end K19ComputedMasks
