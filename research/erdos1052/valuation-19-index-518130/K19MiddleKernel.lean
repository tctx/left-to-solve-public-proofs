import JointListKernel

/-! One support tree can discharge a whole ordered collection of ratio windows. -/
namespace K19Middle
open JointListKernel

abbrev q : Nat := 281474976710656
abbrev extra : Nat := 33
abbrev pad : Nat := 1152921504606846976
abbrev ws : Nat := 79228162514264337593543950336
def low (s : Bool) (k : Nat) :=
  if s then 2*q*ws/(k+extra)-pad else k*(ws/q)-pad
def high (s : Bool) (k : Nat) :=
  if s then 2*q*ws/(max 1 k)+1+pad else (k+extra)*(ws/q)+pad

inductive Keys where
  | leaf (a b : Nat)
  | node (a b : Nat) (left right : Keys)

def Keys.lo : Keys → Nat | .leaf a _ | .node a _ _ _ => a
def Keys.hi : Keys → Nat | .leaf _ b | .node _ b _ _ => b

def Keys.has (k : Nat) : Keys → Bool
  | .leaf a b => a≤k && k≤b
  | .node a b l r => a≤k && k≤b && (if k≤l.hi then l.has k else r.has k)

structure Measures where
  must0 : Nat × Nat
  must1 : Nat × Nat
  may0 : Nat
  may1 : Nat

def measure (I : Input) (x : State) : Measures :=
  ⟨productPair (x.must false), productPair (x.must true),
    upperN I.cutoff (bump scale I.capN I.capD) (x.may false),
    upperN I.cutoff (bump scale I.capN I.capD) (x.may true)⟩

def stopped (m : Measures) (a b : Nat) : Bool :=
  high false b*m.must0.2≤m.must0.1*ws || high true a*m.must1.2≤m.must1.1*ws ||
  m.may0*ws≤low false a*scale || m.may1*ws≤low true b*scale

def Keys.reject (m : Measures) : Keys → Bool
  | .leaf a b => stopped m a b
  | .node a b l r => stopped m a b || (l.reject m && r.reject m)

def collision (x : State) (s : Bool) := (x.must s).any fun p=> !(x.may s).any fun l=>l.value==p

inductive Trace where
  | close
  | split (p : Nat) (absent zero one : Trace)
  | invalid (s : Bool)

def verify (I : Input) (t : Keys) (x : State) : Trace → Bool
  | .close => t.reject (measure I x)
  | .invalid s => collision x s
  | .split p a b c => verify I t (absent I x p) a && verify I t (choose I x false p) b &&
    verify I t (choose I x true p) c

inductive Cover where
  | terminal (tr : Trace)
  | fork (left right : Cover)

def cover (I : Input) (t : Keys) (x : State) (gs : List (List Nat)) : Cover → Bool
  | .terminal tr => verify I t x tr
  | .fork l r => match gs with
    | [] => false
    | g::rest => cover I t (cluster I false x g) rest l && cover I t (cluster I true x g) rest r

end K19Middle
