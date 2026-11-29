import K19AllMaskTransfer

/-! Each constructed row gets its own value from the shared array. This
invariant survives every chunk independently of the encoded factor data. -/
namespace K19StructuralGraph
open K19PoolDecoder K19ForwardMasks K19ComputedMasks K19AllMaskTransfer

private theorem chunk_values (values : Array Nat) (k s : Nat) (rs : Array Row)
    (old : ∀r∈rs,values[r.index]! = r.value) :
    ∀r∈rowChunk values k s rs,values[r.index]! = r.value := by
  induction k generalizing s rs with
  | zero => exact old
  | succ k ih =>
    apply ih
    intro r hr
    rcases Array.mem_push.mp hr with prev|rfl
    · exact old r prev
    · rfl

theorem numbers : ∀r∈rows,name r.index=r.value := by
  have keep (cs : List (Nat×Nat)) (rs : Array Row)
      (old : ∀r∈rs,forest.values[r.index]! = r.value) :
      ∀r∈cs.foldl (fun a row=>rowChunk forest.values row.1 row.2 a) rs,
        forest.values[r.index]! = r.value := by
    induction cs generalizing rs with
    | nil => exact old
    | cons c cs ih => exact ih _ (chunk_values _ _ _ _ old)
  intro r hr
  exact keep chunks #[] (by simp) r (Array.mem_toList_iff.mp hr)

#print axioms numbers
end K19StructuralGraph
