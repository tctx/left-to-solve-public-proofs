import Std

/-! Search transitions on a literal inventory. The index in each label is
used only to read a previously certified reachability mask. -/
namespace JointListKernel
structure Label where
  index : Nat
  value : Nat
deriving DecidableEq, Repr

inductive MaskMap where
  | nil
  | node (left : MaskMap) (key value : Nat) (right : MaskMap)

def MaskMap.get (m : MaskMap) (p : Nat) : Nat :=
  match m with
  | .nil => 0
  | .node l k v r => if p<k then l.get p else if p=k then v else r.get p

structure Input where
  pool : List Label
  above : MaskMap
  clash : MaskMap
  cutoff : Nat
  capN : Nat
  capD : Nat
  low : Bool → Nat
  high : Bool → Nat

def scale : Nat := 2^112
def windowscale : Nat := 2^96
def bump (n a b : Nat) : Nat := n*a/b+1
def upperN (t base : Nat) : List Label → Nat
  | [] => base
  | p::ps => bump (bump (upperN t base ps) (max 1 p.value+1) (max 1 p.value)) (t+1) (t-1)
def productPair : List Nat → Nat × Nat
  | [] => (1,1)
  | p::ps => let (n,d) := productPair ps; ((if p=0 then 1 else p+1)*n,(max 1 p)*d)
def highHit (h : Nat) (must : List Nat) : Bool :=
  let (n,d):=productPair must
  decide (h*d≤n*windowscale)

structure State where
  must : Bool → List Nat
  may : Bool → List Label
def empty (l : List Label) : State := ⟨fun _=>[],fun _=>l⟩
def dropMask (m : Nat) (l : List Label) : List Label := l.filter fun p=> !m.testBit p.index
def ban (I : Input) (x : State) (s : Bool) (v : Nat) : State :=
  ⟨x.must,fun t=>if t=s then dropMask (I.above.get v) (x.may t) else x.may t⟩
def absent (I : Input) (x : State) (v : Nat) : State :=
  ⟨x.must,fun t=>dropMask (I.above.get v) (x.may t)⟩
def choose (I : Input) (x : State) (s : Bool) (v : Nat) : State :=
  ⟨fun t=>if t=s then (x.must t).insert v else x.must t,fun t=>
    let remaining:=dropMask (I.clash.get v) (x.may t)
    if t=s then remaining else dropMask (I.above.get v) remaining⟩

inductive Trace where
  | collision (s : Bool)
  | tooLarge (s : Bool)
  | tooSmall (s : Bool)
  | excludeOne (s : Bool) (v : Nat) (next : Trace)
  | split (v : Nat) (none left right : Trace)

def verify (I : Input) (x : State) : Trace → Bool
  | .collision s => (x.must s).any fun p => !(x.may s).any fun v=>v.value==p
  | .tooLarge s => highHit (I.high s) (x.must s)
  | .tooSmall s => decide (upperN I.cutoff (bump scale I.capN I.capD) (x.may s)*windowscale ≤ I.low s*scale)
  | .excludeOne s v k => highHit (I.high s) ((x.must s).insert v) && verify I (ban I x s v) k
  | .split v a b c =>
    verify I (absent I x v) a && verify I (choose I x false v) b && verify I (choose I x true v) c

inductive Cover where
  | close (k : Trace)
  | next (left right : Cover)
def cluster (I : Input) (s : Bool) (x : State) : List Nat → State
  | [] => x
  | v::vs => cluster I s (choose I x s v) vs
def cover (I : Input) (x : State) (groups : List (List Nat)) : Cover → Bool
  | .close k => verify I x k
  | .next l r =>
    match groups with
    | []=>false
    | g::gs=>cover I (cluster I false x g) gs l && cover I (cluster I true x g) gs r
end JointListKernel
