import K19MiddleKernel

/-! Filter an immutable label pool via a bitset. All graph updates clear bits. -/
namespace K19Middle.Bits
open JointListKernel

def dropBits (m ban : Nat) : Nat := m ^^^ (m &&& ban)

def poolOf (I : Input) (m : Nat) : List Label :=
  I.pool.filter fun p=>m.testBit p.index

structure BState where
  required : Bool → List Nat
  allowed : Bool → Nat

def toState (I : Input) (x : BState) : State := ⟨x.required,fun s=> poolOf I (x.allowed s)⟩

def absentB (I : Input) (x : BState) (v : Nat) : BState :=
  ⟨x.required,fun s=>dropBits (x.allowed s) (I.above.get v)⟩

def selectB (I : Input) (x : BState) (s : Bool) (v : Nat) : BState :=
  ⟨fun t=>if t=s then (x.required t).insert v else x.required t,
   fun t=>let m:=dropBits (x.allowed t) (I.clash.get v)
          if t=s then m else dropBits m (I.above.get v)⟩

theorem pool_drop (I : Input) (m g : Nat) :
    poolOf I (dropBits m g)=dropMask g (poolOf I m) := by
  unfold poolOf dropMask dropBits
  rw [List.filter_filter]
  apply List.filter_congr
  intro a _
  simp only [Nat.testBit_xor,Nat.testBit_and]
  cases m.testBit a.index <;> cases g.testBit a.index <;> rfl

theorem absent_eq (I : Input) (x : BState) (v : Nat) :
    toState I (absentB I x v)=absent I (toState I x) v := by
  unfold toState absentB absent
  congr; funext s; exact pool_drop _ _ _

theorem select_eq (I : Input) (x : BState) (s : Bool) (v : Nat) :
    toState I (selectB I x s v)=choose I (toState I x) s v := by
  unfold toState selectB choose
  congr; funext t; by_cases st : t=s <;> simp [st,pool_drop]


def check (I : Input) (t : Keys) (x : BState) : K19Middle.Trace → Bool
  | .close => t.reject (measure I (toState I x))
  | .invalid s => collision (toState I x) s
  | .split p a b c =>
    check I t (absentB I x p) a && check I t (selectB I x false p) b &&
    check I t (selectB I x true p) c

theorem check_eq (I : Input) (t : Keys) (x : BState) (tr : K19Middle.Trace) :
    check I t x tr=K19Middle.verify I t (toState I x) tr := by
  induction tr generalizing x with
  | close => rfl
  | invalid => rfl
  | split p a b c ia ib ic =>
    simp only [check,K19Middle.verify,ia,ib,ic,absent_eq,select_eq]

def clusterB (I : Input) (s : Bool) (x : BState) : List Nat → BState
  | [] => x
  | p::ps => clusterB I s (selectB I x s p) ps

theorem cluster_eq (I : Input) (s : Bool) (x : BState) (ps : List Nat) :
    toState I (clusterB I s x ps)=cluster I s (toState I x) ps := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih => simp only [clusterB,cluster,ih,select_eq]

end K19Middle.Bits
