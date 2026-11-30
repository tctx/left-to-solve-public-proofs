import K19Mixed

/-! Banned labels are stored as a bitmask along each branch. Its projection
is the list state of the independently certified search. -/
namespace K19BitSearch
open JointListKernel

structure SState where
  must : Bool → List Nat
  banned : Bool → Nat

def initial : SState := ⟨fun _=>[], fun _=>0⟩
def project (I : Input) (x : SState) : State :=
  ⟨x.must, fun t=>dropMask (x.banned t) I.pool⟩
def ban (I : Input) (x : SState) (s : Bool) (v : Nat) : SState :=
  ⟨x.must, fun t=>if t=s then x.banned t ||| I.above.get v else x.banned t⟩
def absent (I : Input) (x : SState) (v : Nat) : SState :=
  ⟨x.must, fun t=>x.banned t ||| I.above.get v⟩
def choose (I : Input) (x : SState) (s : Bool) (v : Nat) : SState :=
  ⟨fun t=>if t=s then (x.must t).insert v else x.must t, fun t=>
    let b:=x.banned t ||| I.clash.get v
    if t=s then b else b ||| I.above.get v⟩

def verify (I : Input) (x : SState) : Trace → Bool
  | .collision s => (x.must s).any fun p=>!((project I x).may s).any fun l=>l.value==p
  | .tooLarge s => highHit (I.high s) (x.must s)
  | .tooSmall s =>
    let U:=(project I x).may s
    decide (upperN I.cutoff (bump scale I.capN I.capD) U*windowscale ≤ I.low s*scale) ||
      K19Mixed.rootLowHit I (I.low s) (x.must s) U
  | .excludeOne s v k => highHit (I.high s) ((x.must s).insert v) && verify I (ban I x s v) k
  | .split v a b c =>
    verify I (absent I x v) a && verify I (choose I x false v) b && verify I (choose I x true v) c

def cluster (I : Input) (s : Bool) (x : SState) : List Nat → SState
  | [] => x
  | v::vs => cluster I s (choose I x s v) vs

def cover (I : Input) (x : SState) (groups : List (List Nat)) : Cover → Bool
  | .close k => verify I x k
  | .next l r => match groups with
    | []=>false
    | g::gs=>cover I (cluster I false x g) gs l && cover I (cluster I true x g) gs r

private theorem drop_union (a b : Nat) (l : List Label) :
    dropMask a (dropMask b l) = dropMask (b ||| a) l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases ha : a.testBit x.index <;> cases hb : b.testBit x.index <;>
      simp_all [dropMask,Nat.testBit_or]

private theorem extS {x y : State} (hm : x.must=y.must) (hu : x.may=y.may) : x=y := by
  cases x; cases y; congr

theorem initial_eq (I : Input) : project I initial = empty I.pool := by
  apply extS
  · rfl
  funext t
  simp [project,initial,empty,dropMask]

private theorem ban_eq (I : Input) (x : SState) (s : Bool) (v : Nat) :
    project I (ban I x s v)=JointListKernel.ban I (project I x) s v := by
  apply extS
  · rfl
  funext t
  by_cases eq : t=s <;> simp [project,ban,JointListKernel.ban,eq,drop_union]

private theorem absent_eq (I : Input) (x : SState) (v : Nat) :
    project I (absent I x v)=JointListKernel.absent I (project I x) v := by
  apply extS
  · rfl
  funext t
  simp [project,absent,JointListKernel.absent,drop_union]

private theorem choose_eq (I : Input) (x : SState) (s : Bool) (v : Nat) :
    project I (choose I x s v)=JointListKernel.choose I (project I x) s v := by
  apply extS
  · rfl
  funext t
  by_cases eq : t=s <;> simp [project,choose,JointListKernel.choose,eq,drop_union]

theorem verify_eq (I : Input) (x : SState) (k : Trace) :
    verify I x k = K19Mixed.rootVerify I (project I x) k := by
  induction k generalizing x with
  | collision _ => rfl
  | tooLarge _ => rfl
  | tooSmall _ => rfl
  | excludeOne s v k ih => simp only [verify,K19Mixed.rootVerify,ih,ban_eq];rfl
  | split v a b c ia ib ic => simp only [verify,K19Mixed.rootVerify,ia,ib,ic,absent_eq,choose_eq]

private theorem cluster_eq (I : Input) (x : SState) (s : Bool) (g : List Nat) :
    project I (cluster I s x g)=JointListKernel.cluster I s (project I x) g := by
  induction g generalizing x with
  | nil => rfl
  | cons p ps ih => simp only [cluster,JointListKernel.cluster,ih,choose_eq]

theorem cover_eq (I : Input) (x : SState) (g : List (List Nat)) (k : Cover) :
    cover I x g k=K19Mixed.rootCover I (project I x) g k := by
  induction k generalizing x g with
  | close k => simpa only [cover,K19Mixed.rootCover] using (verify_eq I x k)
  | next l r il ir =>
    cases g with
    | nil => rfl
    | cons h gs => simp only [cover,K19Mixed.rootCover,il,ir,cluster_eq]

end K19BitSearch
#print axioms K19BitSearch.cover_eq
