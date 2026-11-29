import K19CoefficientTrace

namespace K19Middle.PackedTrace
open JointListKernel Bits Eager Fragments

inductive Token where
  | close
  | invalid (side : Bool)
  | split (pivot : Nat)

inductive Code where
  | symbol (t : Token)
  | fork (left right : Code)

def read (n : Nat) : Code → Option (Token × Nat)
  | .symbol t => some (t,n)
  | .fork l r => if n<2 then none else if n%2=0 then read (n/2) l else read (n/2) r

def parse (code : Code) : Nat → Nat → Option (K19Middle.Trace × Nat)
  | 0, _ => none
  | k+1,n => do
    let (token,rest) ← read n code
    match token with
    | .close => return (.close,rest)
    | .invalid b => return (.invalid b,rest)
    | .split p =>
      let (a,r) ← parse code k rest
      let (b,r) ← parse code k r
      let (c,r) ← parse code k r
      return (.split p a b c,r)

def accepts (code : Code) (k bits : Nat) (check : K19Middle.Trace → Bool) :=
  match parse code k bits with
  | some (tr,1) => check tr
  | _ => false

theorem witness (code : Code) (k bits : Nat) (check : K19Middle.Trace → Bool)
    (h : accepts code k bits check=true) : ∃tr,check tr=true := by
  unfold accepts at h
  split at h
  next tr _ => exact ⟨tr,h⟩
  next => contradiction

#print axioms witness
end K19Middle.PackedTrace
