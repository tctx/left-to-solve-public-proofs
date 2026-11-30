import K19IndexedCollision

namespace K19WholeTrace
open JointListKernel K19Middle K19Middle.Bits K19Middle.Eager K19Middle.Fragments

inductive Trace where
  | close
  | invalid (side : Bool)
  | lower
  | upper
  | split (p : Nat) (absent left right : Trace)

def tooSmall (u : Nat) := decide (u*2^80≤(2*2^80-3)*scale)

def run (I : Input) (ks : Keys) (tree : K19Coefficient.Tree) (t : IndexedCollision.Index)
    (x : Snapshot) : Trace → Bool
  | .close => K19Coefficient.close I tree ks x
  | .invalid s => IndexedCollision.invalid t x s
  | .lower => highHit (2*windowscale) (x.must0++x.must1)
  | .upper =>
    let base:=bump scale I.capN I.capD
    tooSmall (K19Coefficient.bound tree base (x.may0 ||| x.may1))
  | .split v a b c =>
    run I ks tree t (next I x v none) a &&
    run I ks tree t (next I x v (some false)) b &&
    run I ks tree t (next I x v (some true)) c

theorem contains {I : Input} (x : Snapshot) (s : Bool) {v : Nat}
    (hit : ∃l∈(toState I x.toBits).may s,l.value=v) :
    ∃l∈poolOf I (x.may0 ||| x.may1),l.value=v := by
  obtain ⟨l,mem,eq⟩ := hit
  obtain ⟨pool,yes⟩ := List.mem_filter.mp mem
  refine ⟨l,List.mem_filter.mpr ⟨pool,?_⟩,eq⟩
  rw [Nat.testBit_or]
  cases s
  · exact Bool.or_eq_true_iff.mpr (Or.inl yes)
  · exact Bool.or_eq_true_iff.mpr (Or.inr yes)
#print axioms contains
end K19WholeTrace
