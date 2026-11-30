import K19KernelMap
namespace K19KernelTrie
open K19KernelMap
inductive Trie (α : Type) where
 | nil
 | node (tail : Map α) (left right : Trie α)
deriving Inhabited
def tail : Trie α → Map α | .nil=>.nil | .node a _ _=>a
def left : Trie α → Trie α | .nil=>.nil | .node _ l _=>l
def right : Trie α → Trie α | .nil=>.nil | .node _ _ r=>r

def get : Nat → Nat → Trie α → Option α
 | 0,v,t=>K19KernelMap.get v (tail t)
 | d+1,v,t=>if v%2=0 then get d (v/2) (left t) else get d (v/2) (right t)
def insert : Nat → Nat → α → Trie α → Trie α
 | 0,v,a,t=>.node (put v a (tail t)) (left t) (right t)
 | d+1,v,a,t=>if v%2=0 then .node (tail t) (insert d (v/2) a (left t)) (right t)
   else .node (tail t) (left t) (insert d (v/2) a (right t))

theorem get_insert (d v i : Nat) (a : α) (t : Trie α) :
    get d i (insert d v a t)=if i=v then some a else get d i t := by
  induction d generalizing v i t with
  | zero => exact get_put _ _ _ _
  | succ d ih =>
    by_cases ve : v%2=0 <;> by_cases ie : i%2=0
    · have iff : i/2=v/2 ↔ i=v := by omega
      simp only [get,insert,ve,ie,if_true,left,ih,iff]
    · have ne : i≠v := by omega
      simp only [get,insert,ve,ie,if_true,if_false,right,ne]
    · have ne : i≠v := by omega
      simp only [get,insert,ve,ie,if_true,if_false,left,ne]
    · have iff : i/2=v/2 ↔ i=v := by omega
      simp only [get,insert,ve,ie,if_false,right,ih,iff]

@[simp] theorem get_nil (d i : Nat) : get d i (.nil : Trie α)=none := by
  induction d generalizing i with
  | zero=>rfl
  | succ d ih=>simp [get,left,right,ih]
end K19KernelTrie

namespace K19TrieValue
open K19KernelTrie JointListKernel K19Middle K19Middle.Bits
abbrev Table:=Trie (List Nat)
def indices (m : Table) (v : Nat) := (get 13 v m).getD []
def build : List Label → Table
 | []=>.nil
 | l::ls=>let m:=build ls;insert 13 l.value (l.index::indices m l.value) m
theorem lookup (ls : List Label) (v : Nat) :
    indices (build ls) v=((ls.filter (fun l=>l.value==v)).map Label.index) := by
  induction ls with
  | nil => simp [build,indices]
  | cons l ls ih =>
    by_cases eq:l.value=v
    · subst v;simp [build,indices,get_insert];exact ih
    · have ne : (l.value==v)=false := beq_eq_false_iff_ne.mpr eq
      simp [build,indices,get_insert,Ne.symm eq,ne];exact ih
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
end K19TrieValue

/- Tiny positive tests force both dictionary backends through the kernel. -/
example : K19KernelMap.get 3 (K19KernelMap.put 3 7 K19KernelMap.Map.nil)=some 7 := by decide +kernel
example : K19TrieValue.indices (K19TrieValue.build [⟨0,3⟩,⟨1,5⟩]) 5=[1] := by decide +kernel
#print axioms K19TrieValue.collision_eq
