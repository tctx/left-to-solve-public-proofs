import K19MassMemo
namespace K19Middle.Memo
open Bits Shape Eager JointListKernel

structure Result where
  passed : Bool
  pos : Nat
  mem : Cache

def Result.agrees (r : Result) (out : Bool × Nat) (I : Input) :=
  r.passed=out.1 ∧ r.pos=out.2 ∧ Good I r.mem

def endAt (I : Input) (t : Keys) (x : Snapshot) (pos : Nat) (m : Cache) : Result :=
  let a := measureLeaf I t x m
  ⟨a.1,pos+1,a.2⟩

theorem end_sound (I : Input) (t : Keys) (x : Snapshot) (pos : Nat) {m : Cache} (ok : Good I m) :
    (endAt I t x pos m).agrees (terminal I t x.toBits,pos+1) I :=
  ⟨(leaf_sound I t x ok).1,rfl,(leaf_sound I t x ok).2⟩

def run (I : Input) (t : Keys) (wire : Array Nat) : Nat → Nat → Snapshot → Cache → Result
  | 0,pos,x,m => endAt I t x pos m
  | fuel+1,pos,x,m =>
    if splitAt wire pos then
      let p := pivot I x.toBits
      let a := run I t wire fuel (pos+1) (store (absentB I x.toBits p)) m
      let b := run I t wire fuel a.pos (store (selectB I x.toBits false p)) a.mem
      let c := run I t wire fuel b.pos (store (selectB I x.toBits true p)) b.mem
      ⟨a.passed && b.passed && c.passed,c.pos,c.mem⟩
    else endAt I t x pos m

theorem run_sound (I : Input) (t : Keys) (wire : Array Nat) (fuel pos : Nat) (x : Snapshot)
    {m : Cache} (ok : Good I m) : (run I t wire fuel pos x m).agrees (fast I t wire fuel pos x) I := by
  induction fuel generalizing pos x m with
  | zero => exact end_sound I t x pos ok
  | succ fuel ih =>
    simp only [run,fast]
    split
    next =>
      let p := pivot I x.toBits
      let l := store (absentB I x.toBits p)
      let y := store (selectB I x.toBits false p)
      let z := store (selectB I x.toBits true p)
      let a := run I t wire fuel (pos+1) l m
      let b := run I t wire fuel a.pos y a.mem
      have ha := ih (pos+1) l ok
      have hb := ih a.pos y ha.2.2
      have hc := ih b.pos z hb.2.2
      let c := run I t wire fuel b.pos z b.mem
      let A := fast I t wire fuel (pos+1) l
      let B := fast I t wire fuel A.2 y
      let C := fast I t wire fuel B.2 z
      have ap : a.pos=A.2 := ha.2.1
      have bp : b.pos=B.2 := hb.2.1.trans (congrArg (fun j=>(fast I t wire fuel j y).2) ap)
      have ah : a.passed=A.1 := ha.1
      have bh : b.passed=B.1 := hb.1.trans (congrArg (fun j=>(fast I t wire fuel j y).1) ap)
      have ch : c.passed=C.1 := hc.1.trans (congrArg (fun j=>(fast I t wire fuel j z).1) bp)
      have cp : c.pos=C.2 := hc.2.1.trans (congrArg (fun j=>(fast I t wire fuel j z).2) bp)
      change (a.passed && b.passed && c.passed)=(A.1 && B.1 && C.1) ∧ c.pos=C.2 ∧ Good I c.mem
      exact ⟨by rw [ah,bh,ch],cp,hc.2.2⟩
    next => exact end_sound I t x pos ok

def checkCover (I : Input) (t : Keys) (p : Program) : List (List Nat) → Nat → Snapshot → Bool
  | [],k,x => (run I t (p k).2 (p k).1 0 x ∅).passed
  | g::gs,k,x =>
    checkCover I t p gs (2*k) (store (clusterB I false x.toBits g)) &&
    checkCover I t p gs (2*k+1) (store (clusterB I true x.toBits g))

theorem cover_eq (I : Input) (t : Keys) (p : Program) (gs : List (List Nat)) (k : Nat) (x : Snapshot) :
    checkCover I t p gs k x = Eager.cover I t p gs k x := by
  induction gs generalizing k x with
  | nil => exact (run_sound I t _ _ _ x (m:=∅) (by simp [Good])).1
  | cons g gs ih => simp only [checkCover,Eager.cover,ih]

theorem certified (I : Input) (t : Keys) (p : Program) (gs : List (List Nat))
    (ok : checkCover I t p gs 0 (store (initial I))=true) :
    ∃c,K19Middle.cover I t (empty I.pool) gs c=true := by
  rw [cover_eq,Eager.cover_eq,restore] at ok
  simpa only [initial_eq] using Shape.cover_sound I t p gs 0 _ ok

#print axioms certified
#print axioms run_sound
end K19Middle.Memo
