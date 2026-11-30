import K19ReverseClashes
import K19PrefixInventory
import K19JointTransfer

/-! Reuse one reverse pass and one child-to-consumer table across all pruning
requests for a cutoff. Each guard ties its decoded index to its value. -/
namespace K19BackMaps
open K19ComputedMasks K19ForwardMasks K19PrefixInventory K19JointRequests K19JointTransfer JointListKernel
def entries (m : Nat) := (localRows m).toList
def ancestry (m : Nat) := K19ReverseAncestors.table (localRows m).size (entries m)
def consumers (m : Nat) := K19ReverseClashes.owners (localRows m).size (entries m)
def aEntry (rs : Array Row) (a : K19ReverseAncestors.Table) (v i : Nat) := match rs[i]? with
 | some q => if q.value=v && q.index=i then K19ReverseAncestors.get a i else 0
 | none => 0
def cEntry (rs : Array Row) (a : K19ReverseAncestors.Table) (o : K19ReverseClashes.Owners) (v i : Nat) := match rs[i]? with
 | some q => if q.value=v then K19ReverseClashes.mask a o q else 0
 | none => 0
def aMap (m : Nat) := aboveRequests.materialize (aEntry (localRows m) (ancestry m))
def cMap (m : Nat) := clashRequests.materialize (cEntry (localRows m) (ancestry m) (consumers m))

theorem in_full {m : Nat} {r : Row} (hr : r∈entries m) : r∈rows := by
  obtain ⟨t,h⟩ := local_extends m
  unfold rows
  rw [h,Array.toList_append,List.mem_append]
  exact Or.inl hr

theorem seen {m i : Nat} {q : Row} (eq : (localRows m)[i]?=some q) : q∈entries m := by
  obtain ⟨h,rfl⟩:=getElem?_eq_some_iff.mp eq
  exact Array.mem_toList_iff.mpr (Array.getElem_mem h)

theorem sound_table {m : Nat} {X : Nat→Prop} (numbers : ∀r∈rows,name r.index=r.value)
    (down : ∀r∈rows,X r.value → ∀c∈r.kids,X (name c)) :
    K19ReverseAncestors.Safe (fun i=>X (name i)) (ancestry m) := by
  apply K19ReverseAncestors.every
  intro r hr c hc rx
  exact down _ (in_full hr) (numbers r (in_full hr) ▸ rx) c hc

theorem ancestor (m : Nat) {X : Nat→Prop} {v : Nat} {p : Label} (hp : p∈labels)
    (numbers : ∀r∈rows,name r.index=r.value) (down : ∀r∈rows,X r.value → ∀c∈r.kids,X (name c))
    (marked : ((aMap m).get v).testBit p.index=true) (yes : X p.value) : X v := by
  obtain ⟨i,_,bit⟩:=Requests.hit (triv aboveRequests) marked
  cases eq : (localRows m)[i]? with
  | none => simp [aEntry,eq] at bit
  | some q =>
    simp only [aEntry,eq] at bit
    split at bit
    next matchQ =>
      have same : q.value=v ∧ q.index=i := by simpa using matchQ
      have xi := K19ReverseAncestors.get_safe (sound_table (m:=m) numbers down) bit
        (pool_value hp numbers ▸ yes)
      rw [←same.2,numbers q (in_full (seen eq)),same.1] at xi
      exact xi
    next => simp at bit

theorem conflicting (m : Nat) {X Y : Nat→Prop} {v : Nat} {p : Label} (hp : p∈labels)
    (numbers : ∀r∈rows,name r.index=r.value)
    (down : ∀r∈rows,Y r.value → ∀c∈r.kids,Y (name c))
    (unique : ∀r∈rows,∀t∈rows,Y r.value → X t.value → ∀c∈r.kids,c∈t.kids → r.value=t.value)
    (marked : ((cMap m).get v).testBit p.index=true) (yes : X v) : ¬Y p.value := by
  obtain ⟨i,_,bit⟩:=Requests.hit (triv clashRequests) marked
  cases eq : (localRows m)[i]? with
  | none => simp [cEntry,eq] at bit
  | some q =>
    simp only [cEntry,eq] at bit
    split at bit
    next matchQ =>
      intro use
      have uq := K19ReverseClashes.mask_safe q (sound_table (m:=m) numbers down)
        (K19ReverseClashes.valid (localRows m).size (entries m))
      exact uq (fun r hr yr c hc hcq=>unique _ (in_full hr) _ (in_full (seen eq))
        (numbers r (in_full hr) ▸ yr) (matchQ ▸ yes) c hc hcq) bit (pool_value hp numbers ▸ use)
    next => simp at bit
end K19BackMaps
#print axioms K19BackMaps.ancestor
#print axioms K19BackMaps.conflicting
