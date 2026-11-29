import JointListKernel

/-! A binary index lets terminal cuts skip complete subtrees of banned labels
with one machine-integer bit test. Every projected list is definitionally ordered
like the original inventory. -/
namespace K19SparsePool
open JointListKernel
def bits : List Label → Nat
 | [] => 0
 | l::ls => 2^l.index ||| bits ls

theorem covered_bit {l : Label} {ls : List Label} (mem : l∈ls) : (bits ls).testBit l.index=true := by
  induction ls with
  | nil => simp at mem
  | cons a ls ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · simp [bits,Nat.testBit_or]
    · simp [bits,Nat.testBit_or,ih h]

inductive Tree where
 | leaf (values : List Label)
 | fork (mask : Nat) (l r : Tree)

def values : Tree → List Label
 | .leaf ls=>ls
 | .fork _ l r=>values l ++ values r

def build : Nat → List Label → Tree
 | 0, ls=>.leaf ls
 | n+1, ls=>
   let k:=ls.length/2
   .fork (bits ls) (build n (ls.take k)) (build n (ls.drop k))

def project (m : Nat) : Tree → List Label
 | .leaf ls => dropMask m ls
 | .fork mask l r => if m &&& mask = mask then [] else project m l ++ project m r

theorem project_eq (depth m : Nat) (ls : List Label) : project m (build depth ls)=dropMask m ls := by
  induction depth generalizing ls with
  | zero => rfl
  | succ d ih =>
    simp only [build,project]
    split
    next eq =>
      symm
      apply List.filter_eq_nil_iff.mpr
      intro l mem
      have h:=congrArg (fun n : Nat => n.testBit l.index) eq
      have on := covered_bit mem
      simpa [Nat.testBit_and,on] using h
    next ne =>
      rw [ih,ih]
      simp only [dropMask,←List.filter_append,List.take_append_drop]
end K19SparsePool
#print axioms K19SparsePool.project_eq
