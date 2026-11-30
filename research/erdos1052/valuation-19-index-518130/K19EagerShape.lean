import K19MiddleShape

/-! Materialize both sides after a branch. This prevents recomputing a
chain of masks on each tested bit of the possible-prime list. -/
namespace K19Middle.Eager
open JointListKernel Bits Shape

structure Snapshot where
  must0 : List Nat
  must1 : List Nat
  may0 : Nat
  may1 : Nat

def Snapshot.toBits (x : Snapshot) : BState :=
  ⟨(fun s=>if s then x.must1 else x.must0),fun s=>if s then x.may1 else x.may0⟩

def store (x : BState) : Snapshot := ⟨x.required false,x.required true,x.allowed false,x.allowed true⟩

theorem restore (x : BState) : (store x).toBits=x := by
  cases x with
  | mk r a =>
    unfold store Snapshot.toBits
    congr <;> funext s <;> cases s <;> rfl

def fast (I : Input) (t : Keys) (wire : Array Nat) : Nat → Nat → Snapshot → Bool × Nat
  | 0,pos,x => (terminal I t x.toBits,pos+1)
  | fuel+1,pos,x =>
    if splitAt wire pos then
      let p := pivot I x.toBits
      let a := fast I t wire fuel (pos+1) (store (absentB I x.toBits p))
      let b := fast I t wire fuel a.2 (store (selectB I x.toBits false p))
      let c := fast I t wire fuel b.2 (store (selectB I x.toBits true p))
      (a.1 && b.1 && c.1,c.2)
    else (terminal I t x.toBits,pos+1)

theorem fast_eq (I : Input) (t : Keys) (wire : Array Nat) (fuel pos : Nat) (x : Snapshot) :
    fast I t wire fuel pos x=walk I t wire fuel pos x.toBits := by
  induction fuel generalizing pos x with
  | zero => rfl
  | succ fuel ih => simp only [fast,walk,ih,restore]

def cover (I : Input) (t : Keys) (program : Program) : List (List Nat) → Nat → Snapshot → Bool
  | [],k,x => (fast I t (program k).2 (program k).1 0 x).1
  | g::gs,k,x =>
    cover I t program gs (2*k) (store (clusterB I false x.toBits g)) &&
    cover I t program gs (2*k+1) (store (clusterB I true x.toBits g))

theorem cover_eq (I : Input) (t : Keys) (program : Program) (gs : List (List Nat)) (k : Nat) (x : Snapshot) :
    cover I t program gs k x=coverPass I t program gs k x.toBits := by
  induction gs generalizing k x with
  | nil => simp only [cover,coverPass,fast_eq]
  | cons g gs ih => simp only [cover,coverPass,ih,restore]

#print axioms cover_eq
end K19Middle.Eager
