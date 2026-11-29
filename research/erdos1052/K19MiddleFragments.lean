import K19MemoSearch
namespace K19Middle.Fragments
open JointListKernel Bits Shape Eager

def Closed (I : Input) (ks : Keys) (x : Snapshot) :=
  ∃tr, K19Middle.verify I ks (toState I x.toBits) tr=true

def next (I : Input) (x : Snapshot) (p : Nat) (s : Option Bool) : Snapshot :=
  store (match s with | none => absentB I x.toBits p | some b => selectB I x.toBits b p)

theorem branch (I : Input) (ks : Keys) (x : Snapshot) (p : Nat)
    (a : Closed I ks (next I x p none))
    (b : Closed I ks (next I x p (some false)))
    (c : Closed I ks (next I x p (some true))) : Closed I ks x := by
  obtain ⟨ta,ha⟩ := a
  obtain ⟨tb,hb⟩ := b
  obtain ⟨tc,hc⟩ := c
  refine ⟨.split p ta tb tc,?_⟩
  simp only [next,restore,absent_eq,select_eq] at ha hb hc
  simp only [verify,ha,hb,hc,Bool.and_self]

theorem solved (I : Input) (ks : Keys) (x : Snapshot) (wire : Array Nat) (fuel pos : Nat)
    (ok : (Memo.run I ks wire fuel pos x ∅).passed=true) : Closed I ks x := by
  have h := (Memo.run_sound I ks wire fuel pos x (m:=∅) (by simp [Memo.Good])).1
  rw [h,Eager.fast_eq] at ok
  exact Shape.sound I ks wire fuel pos x.toBits ok

#print axioms branch
#print axioms solved
end K19Middle.Fragments
