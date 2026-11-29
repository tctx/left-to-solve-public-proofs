import K19ComputedMasks

/-! Build a balanced census tree directly on the graph used by the search.
The same ordinary-prime labels feed both computations. -/
namespace K19InventoryTree
open K19ComputedMasks K19ForwardMasks JointListKernel

def build {α : Type} (empty : α) (node : α → Nat → α → α)
    (rs : Array Row) : Nat → Nat → Nat → α
  | 0,_,_ => empty
  | fuel+1,start,width =>
    if width=0 then empty else
    let half := width/2
    let mid := start+half
    match rs[mid]? with
    | none => empty
    | some row =>
      node (build empty node rs fuel start half) row.value
        (build empty node rs fuel (mid+1) (width-half-1))

theorem invariant {α : Type} {empty : α} {node : α → Nat → α → α}
    {P : α → Prop} {rs : Array Row} (base : P empty)
    (step : ∀r∈rs,∀l t,P l → P t → P (node l r.value t))
    (fuel start width : Nat) : P (build empty node rs fuel start width) := by
  induction fuel generalizing start width with
  | zero => exact base
  | succ fuel ih =>
    simp only [build]
    split
    next => exact base
    next =>
      split
      next => exact base
      next r h =>
        obtain ⟨bound,eq⟩ := getElem?_eq_some_iff.mp h
        exact step r (Array.mem_iff_getElem.mpr ⟨_,bound,eq⟩) _ _ (ih _ _) (ih _ _)

theorem labeled {r : Row} (mem : r∈graph) : ∃l∈labels,l.value=r.value :=
  ⟨⟨r.index,r.value⟩,List.mem_map.mpr ⟨r,Array.mem_toList_iff.mpr mem,rfl⟩,rfl⟩

theorem all_labeled {α : Type} (empty : α) (node : α → Nat → α → α)
    (keys : α → List Nat) (nilKeys : keys empty=[])
    (nodeKeys : ∀l p r,keys (node l p r)=keys l ++ p :: keys r)
    (fuel start width : Nat) :
    ∀p∈keys (build empty node graph fuel start width),∃l∈labels,l.value=p := by
  apply invariant (P:=fun t=>∀p∈keys t,∃l∈labels,l.value=p)
  · simp [nilKeys]
  · intro r hr l t hl ht p hp
    rw [nodeKeys,List.mem_append,List.mem_cons] at hp
    rcases hp with left|eq|right
    · exact hl p left
    · exact eq ▸ labeled hr
    · exact ht p right

#print axioms all_labeled
#print axioms invariant
#print axioms labeled
end K19InventoryTree
