import K19ShallowForkData
import K19FrozenPrefixData

/-! Remove the certified fork labels in one simultaneous traversal of
the two sorted lists. Safety does not require sortedness. -/
namespace K19PrunedInventory
open JointListKernel

def prune : Nat → List Nat → List Nat → List Nat
  | 0,xs,_ => xs
  | _+1,[],_ => []
  | _+1,x::xs,[] => x::xs
  | n+1,x::xs,y::ys =>
    if x<y then x::prune n xs (y::ys)
    else if x=y then prune n xs ys else prune n (x::xs) ys

theorem retain (n : Nat) {p : Nat} {xs ys : List Nat} (mem : p∈xs) (good : p∉ys) :
    p∈prune n xs ys := by
  induction n generalizing xs ys with
  | zero => exact mem
  | succ n ih =>
    cases xs with
    | nil => exact False.elim (List.not_mem_nil mem)
    | cons x xs =>
      cases ys with
      | nil => exact mem
      | cons y ys =>
        simp only [prune]
        split
        · rcases List.mem_cons.mp mem with h|h
          · exact List.mem_cons.mpr (Or.inl h)
          · exact List.mem_cons.mpr (Or.inr (ih h good))
        · split
          · rename_i same
            apply ih _ (fun h=>good (List.mem_cons_of_mem _ h))
            rcases List.mem_cons.mp mem with h|h
            · exact False.elim (good (List.mem_cons.mpr (Or.inl (h.trans same))))
            · exact h
          · exact ih mem (fun h=>good (List.mem_cons_of_mem _ h))

def values := prune 1540 (K19FrozenPrefix.pool.map Label.value) K19ShallowForks.labels
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem count : values.length=940 := by decide +kernel
#print axioms retain
#print axioms count
end K19PrunedInventory
