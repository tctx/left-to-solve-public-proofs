import K19SparseMass
namespace K19KernelMap
inductive Map (α : Type) where
 | nil
 | node (left : Map α) (key : Nat) (value : α) (right : Map α)
deriving Inhabited

def get (v : Nat) : Map α → Option α
 | .nil=>none
 | .node l p a r=>if v<p then get v l else if v=p then some a else get v r

def put (v : Nat) (b : α) : Map α → Map α
 | .nil=>.node .nil v b .nil
 | .node l p a r=>if v<p then .node (put v b l) p a r else
     if v=p then .node l p b r else .node l p a (put v b r)

theorem get_put (m : Map α) (v : Nat) (a : α) (i : Nat) :
    get i (put v a m)=if i=v then some a else get i m := by
  induction m with
  | nil =>
    by_cases e:i=v
    · subst i;simp [get,put]
    · by_cases lt:i<v <;> simp [get,put,lt,e]
  | node l p b r il ir =>
    by_cases vp : v<p
    · by_cases ip : i<p
      · simp [get,put,vp,ip,il]
      · have ne : i≠v := by omega
        simp [get,put,vp,ip,ne]
    · by_cases same : v=p
      · subst p
        by_cases e : i=v
        · subst i;simp [get,put]
        · by_cases lt:i<v <;> simp [get,put,lt,e]
      · by_cases lt : i<p
        · have ne : i≠v := by omega
          simp [get,put,vp,same,lt,ne]
        · by_cases eq : i=p
          · subst p;simp [get,put,vp,same,Ne.symm same]
          · simp [get,put,vp,same,lt,eq,ir]
end K19KernelMap

namespace K19PureValue
open JointListKernel K19KernelMap K19Middle K19Middle.Bits
abbrev Table:=Map (List Nat)
def indices (m : Table) (v : Nat) := (get v m).getD []
def build : List Label → Table
 | []=>.nil
 | l::ls=>let m:=build ls; put l.value (l.index::indices m l.value) m
theorem lookup (ls : List Label) (v : Nat) :
    indices (build ls) v=((ls.filter (fun l=>l.value==v)).map Label.index) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    by_cases eq:l.value=v
    · subst v
      simp [build,indices,get_put]
      exact ih
    · have ne : (l.value==v)=false := beq_eq_false_iff_ne.mpr eq
      simp [build,indices,get_put,Ne.symm eq,ne]
      exact ih

def collisionAt (m : Table) (req : List Nat) (allowed : Nat) :=
  req.any fun p=>!(indices m p).any (fun i=>allowed.testBit i)

theorem collision_eq (I : Input) (x : BState) (s : Bool) :
    collisionAt (build I.pool) (x.required s) (x.allowed s)=collision (toState I x) s := by
  unfold collisionAt collision
  apply List.any_congr rfl
  intro v
  rw [lookup]
  simp only [toState,poolOf,List.any_map,List.any_filter]
  simp only [Function.comp_apply,Bool.and_comm]
end K19PureValue

namespace K19PureMemo
open K19KernelMap JointListKernel K19Middle K19Middle.Bits
abbrev Cache := Map Nat
def bound (I : Input) (k : Nat) := upperN I.cutoff (bump scale I.capN I.capD) (poolOf I k)
def Good (I : Input) (m : Cache) := ∀k v,get k m=some v → v=bound I k
def cached (tr : K19SparsePool.Tree) (I : Input) (k : Nat) (m : Cache) : Nat×Cache :=
  match get k m with
  | some v=>(v,m)
  | none=>
    let v:=K19SparsePool.upper I.cutoff (bump scale I.capN I.capD) k tr
    (v,put k v m)

theorem cached_sound (d : Nat) (I : Input) (k : Nat) {m : Cache} (ok : Good I m) :
    (cached (K19SparsePool.build d I.pool) I k m).1=bound I k ∧ Good I (cached (K19SparsePool.build d I.pool) I k m).2 := by
  unfold cached
  split
  next v h => exact ⟨ok k v h,ok⟩
  next =>
    have val := K19SparsePool.upper_eq I.cutoff (bump scale I.capN I.capD) k d I.pool
    refine ⟨val,?_⟩
    intro j v hj
    rw [get_put] at hj
    split at hj
    next eq => subst j;exact (Option.some.inj hj).symm.trans val
    next => exact ok j v hj
end K19PureMemo
#print axioms K19PureMemo.cached_sound
#print axioms K19PureValue.collision_eq
