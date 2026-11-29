import K19SparsePool
import K19MiddleShape

/-! Skip an entire pool segment whenever no allowed label index occurs there.
The result is exactly the first eligible label in the original order. -/
namespace K19SparsePool
open JointListKernel K19Middle K19Middle.Bits

def pick (m : Nat) (f : Label→Bool) : Tree→Option Label
  | .leaf ls => ls.find? (fun l=>m.testBit l.index && f l)
  | .fork mask l r => if m &&& mask=0 then none else (pick m f l).orElse (fun _=>pick m f r)

private theorem miss {m : Nat} {ls : List Label} (zero : m &&& bits ls=0) (f : Label→Bool) :
    ls.find? (fun l=>m.testBit l.index && f l)=none := by
  apply List.find?_eq_none.mpr
  intro l hl
  have e := congrArg (fun n : Nat=>n.testBit l.index) zero
  have no : m.testBit l.index=false := by simpa [Nat.testBit_and,covered_bit hl] using e
  simp [no]

theorem pick_eq (depth m : Nat) (f : Label→Bool) (ls : List Label) :
    pick m f (build depth ls)=ls.find? (fun l=>m.testBit l.index && f l) := by
  induction depth generalizing ls with
  | zero => rfl
  | succ d ih =>
    simp only [build,pick]
    split
    next eq => exact (miss eq f).symm
    next ne =>
      have lazy_eq (a b : Option Label) : a.orElse (fun _=>b)=a.or b := by cases a <;> rfl
      rw [ih,ih,lazy_eq,←List.find?_append,List.take_append_drop]

def pivot (tree : Tree) (x : BState) :=
  ((pick (x.allowed false ||| x.allowed true)
    (fun l=>!(x.required false).contains l.value && !(x.required true).contains l.value) tree).map Label.value).getD 0

theorem pivot_eq (depth : Nat) (I : Input) (x : BState) :
    pivot (build depth I.pool) x=Shape.pivot I x := by
  simp only [pivot,pick_eq,Shape.pivot,Bool.and_assoc]

#print axioms pivot_eq
end K19SparsePool
