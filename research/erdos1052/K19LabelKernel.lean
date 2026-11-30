import JointListKernel
namespace K19LabelKernel
open JointListKernel
def remove (x : State) (rejectSide : Bool → Bool) (p : Nat) : State :=
  ⟨x.must,fun s=>(x.may s).filter fun l=>!(rejectSide s && l.value==p)⟩

def forbid (I : Input) (x : State) (s : Bool) (p : Nat) :=
  remove (ban I x s p) (fun t=>t==s) p
def skipLabel (I : Input) (x : State) (p : Nat) :=
  remove (absent I x p) (fun _=>true) p
def select (I : Input) (x : State) (s : Bool) (p : Nat) :=
  remove (choose I x s p) (fun t=>t != s) p

def group (I : Input) (s : Bool) (x : State) (g : List Nat) := g.foldl (fun a v=>select I a s v) x
end K19LabelKernel
