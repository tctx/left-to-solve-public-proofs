import K19PureResidual
import K19BitSearch
namespace K19PureResidual
open JointListKernel K19Middle K19Middle.Bits K19Middle.Eager K19PureMemo
def initial (ls : List Label) : Snapshot :=
  let mask:=K19SparsePool.bits ls
  ⟨[],[],mask,mask⟩

theorem starting (I : Input) : toState I (initial I.pool).toBits=empty I.pool := by
  have fixed : poolOf I (K19SparsePool.bits I.pool)=I.pool := by
    apply List.filter_eq_self.mpr
    intro l hl
    exact K19SparsePool.covered_bit hl
  unfold toState empty
  congr
  · funext s;cases s <;> rfl
  · funext s;cases s <;> exact fixed

def passed (tree : K19SparsePool.Tree) (idx : K19TrieValue.Table) (I : Input)
    (groups : List (List Nat)) (t : JointListKernel.Cover) : Bool :=
  (cover tree idx I (initial I.pool) .nil groups t).1

theorem passed_eq (I : Input) (d : Nat) (groups : List (List Nat)) (t : JointListKernel.Cover) :
    passed (K19SparsePool.build d I.pool) (K19TrieValue.build I.pool) I groups t =
      K19BitSearch.cover I K19BitSearch.initial groups t := by
  have good : Good I .nil := by simp [Good,K19KernelMap.get]
  have h := (cover_sound I d (initial I.pool) .nil groups t good).1
  rw [starting] at h
  rw [K19BitSearch.cover_eq,K19BitSearch.initial_eq]
  exact h
end K19PureResidual
#print axioms K19PureResidual.passed_eq
