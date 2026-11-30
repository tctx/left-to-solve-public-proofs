import K19WholeTraceKernel

/-! Verify one branching tree against both choices of names for the two fibres. -/
namespace K19Paired
open JointListKernel K19Middle K19Middle.Eager K19Middle.Fragments K19WholeTrace

def swap (x : Snapshot) : Snapshot := ⟨x.must1,x.must0,x.may1,x.may0⟩

def mirror : K19WholeTrace.Trace → K19WholeTrace.Trace
  | .close => .close
  | .invalid b => .invalid (!b)
  | .lower => .lower
  | .upper => .upper
  | .split v a b c => .split v (mirror a) (mirror c) (mirror b)

theorem swap_next (I : Input) (x : Snapshot) (v : Nat) (s : Option Bool) :
    next I (swap x) v (s.map (!·))=swap (next I x v s) := by
  cases s with
  | none => rfl
  | some b => cases b <;> rfl

def closeBoth (I : Input) (ks : Keys) (tree : K19Coefficient.Tree) (x : Snapshot) :=
  let base := bump scale I.capN I.capD
  let m := productPair x.must0
  let n := productPair x.must1
  let a := K19Coefficient.bound tree base x.may0
  let b := K19Coefficient.bound tree base x.may1
  ks.reject ⟨m,n,a,b⟩ && ks.reject ⟨n,m,b,a⟩

def paired (I : Input) (ks : Keys) (tree : K19Coefficient.Tree) (idx : IndexedCollision.Index)
    (x : Snapshot) : K19WholeTrace.Trace → Bool
  | .close => closeBoth I ks tree x
  | .invalid b => IndexedCollision.invalid idx x b
  | .lower => run I ks tree idx x .lower && run I ks tree idx (swap x) .lower
  | .upper => run I ks tree idx x .upper
  | .split v a b c =>
    paired I ks tree idx (next I x v none) a &&
    paired I ks tree idx (next I x v (some false)) b &&
    paired I ks tree idx (next I x v (some true)) c

theorem accepted {I : Input} {ks : Keys} {tree : K19Coefficient.Tree} {idx : IndexedCollision.Index}
    (tr : K19WholeTrace.Trace) (x : Snapshot) (ok : paired I ks tree idx x tr=true) :
    run I ks tree idx x tr=true ∧ run I ks tree idx (swap x) (mirror tr)=true := by
  induction tr generalizing x with
  | close => exact Bool.and_eq_true_iff.mp ok
  | invalid b => cases b <;> exact ⟨ok,ok⟩
  | lower => exact Bool.and_eq_true_iff.mp ok
  | upper =>
    refine ⟨ok,?_⟩
    simpa only [paired,run,mirror,swap,Nat.or_comm] using ok
  | split v a b c ia ib ic =>
    obtain ⟨⟨oa,ob⟩,oc⟩ := (by simpa only [paired,Bool.and_eq_true] using ok :
      (paired I ks tree idx (next I x v none) a=true ∧
       paired I ks tree idx (next I x v (some false)) b=true) ∧
       paired I ks tree idx (next I x v (some true)) c=true)
    obtain ⟨a0,a1⟩ := ia _ oa
    obtain ⟨b0,b1⟩ := ib _ ob
    obtain ⟨c0,c1⟩ := ic _ oc
    have sa := swap_next I x v none
    have sb := swap_next I x v (some false)
    have sc := swap_next I x v (some true)
    simp only [Option.map, Bool.not_false, Bool.not_true] at sa sb sc
    simp only [run,mirror,Bool.and_eq_true,sa,sb,sc]
    exact ⟨⟨⟨a0,b0⟩,c0⟩,⟨⟨a1,c1⟩,b1⟩⟩

#print axioms accepted
end K19Paired
