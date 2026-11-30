import K19ForwardMasks

/-! Compute all descendant masks by propagating each parent's accumulated
mask to its ordinary children. The closure invariant holds in every order. -/
namespace K19ReverseAncestors
open K19ForwardMasks
abbrev Table := Array Nat
def get (a : Table) (i : Nat) := a[i]?.getD 0
def join (a : Table) (i mask : Nat) := a.modify i (fun old=>old ||| mask)
def step (a : Table) (r : Row) : Table :=
  let x:=get a r.index ||| 2^r.index
  r.kids.foldl (fun a c=>join a c x) (join a r.index (2^r.index))
def table (width : Nat) (rs : List Row) := rs.reverse.foldl step (Array.replicate width 0)

def Safe (W : Nat→Prop) (a : Table) :=
  ∀i m,a[i]?=some m → ∀k,m.testBit k=true → W k → W i

theorem get_safe {W : Nat→Prop} {a : Table} (ok : Safe W a) {i k : Nat}
    (hit : (get a i).testBit k=true) (wk : W k) : W i := by
  cases h : a[i]? with
  | none => simp [get,h] at hit
  | some m => exact ok i m h k (by simpa [get,h] using hit) wk

theorem join_safe {W : Nat→Prop} {a : Table} (ok : Safe W a) (i v : Nat)
    (holds : ∀k,v.testBit k=true → W k → W i) : Safe W (join a i v) := by
  intro j m read k hit wk
  rw [join,Array.getElem?_modify] at read
  by_cases same : i=j
  · subst j
    simp only [if_true] at read
    cases h : a[i]? with
    | none => simp [h] at read
    | some old =>
      simp [h] at read
      subst m
      simp only [Nat.testBit_or,Bool.or_eq_true] at hit
      rcases hit with oldbit|newbit
      · exact ok _ _ h _ oldbit wk
      · exact holds _ newbit wk
  · exact ok j m (by simpa only [same,if_false] using read) k hit wk

theorem step_safe {W : Nat→Prop} {a : Table} (ok : Safe W a) (r : Row)
    (down : ∀c∈r.kids,W r.index → W c) : Safe W (step a r) := by
  have self : ∀k,(2^r.index).testBit k=true → W k → W r.index := by
    intro k h wk
    have eq : r.index=k := of_decide_eq_true (Nat.testBit_two_pow ▸ h)
    exact eq ▸ wk
  have loc : ∀k,(get a r.index ||| 2^r.index).testBit k=true → W k → W r.index := by
    intro k h wk
    simp only [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with prev|base
    · exact get_safe ok prev wk
    · exact self _ base wk
  have push (cs : List Nat) (inc : ∀c∈cs,c∈r.kids) (acc : Table) (good : Safe W acc) :
      Safe W (cs.foldl (fun z c=>join z c (get a r.index ||| 2^r.index)) acc) := by
    induction cs generalizing acc with
    | nil => exact good
    | cons c cs ih =>
      apply ih (fun t h=>inc _ (List.mem_cons_of_mem _ h)) _
      exact join_safe good _ _ (fun k h wk=>down _ (inc c List.mem_cons_self) (loc k h wk))
  exact push r.kids (fun _ h=>h) _ (join_safe ok _ _ self)

theorem every {W : Nat→Prop} (width : Nat) (rs : List Row)
    (down : ∀r∈rs,∀c∈r.kids,W r.index → W c) : Safe W (table width rs) := by
  have run (ls : List Row) (inc : ∀r∈ls,r∈rs) (acc : Table) (ok : Safe W acc) :
      Safe W (ls.foldl step acc) := by
    induction ls generalizing acc with
    | nil => exact ok
    | cons r ls ih =>
      exact ih (fun t h=>inc _ (List.mem_cons_of_mem _ h)) _ (step_safe ok r (down r (inc r List.mem_cons_self)))
  apply run rs.reverse (by simp)
  intro i m read k hit
  rw [Array.getElem?_replicate] at read
  split at read
  · simp only [Option.some.injEq] at read
    subst m
    simp at hit
  · contradiction

end K19ReverseAncestors
#print axioms K19ReverseAncestors.every
