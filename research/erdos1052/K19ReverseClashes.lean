import K19ReverseAncestors
namespace K19ReverseClashes
open K19ForwardMasks
open K19ReverseAncestors (Table)
abbrev Owners := Array (List Row)
def ownersAt (a : Owners) (i : Nat) := a[i]?.getD []
def add (a : Owners) (r : Row) := r.kids.foldl (fun a i=>a.modify i (fun old=>r::old)) a
def owners (width : Nat) (rs : List Row) := rs.foldl add (Array.replicate width [])

def Valid (rs : List Row) (a : Owners) := ∀i xs,a[i]?=some xs → ∀r∈xs,r∈rs ∧ i∈r.kids

private theorem one {rs : List Row} {a : Owners} (ok : Valid rs a) {r : Row} (hr : r∈rs)
    {c : Nat} (hc : c∈r.kids) : Valid rs (a.modify c (fun xs=>r::xs)) := by
  intro i xs read v mem
  rw [Array.getElem?_modify] at read
  by_cases eq : c=i
  · subst i
    simp only [if_true] at read
    cases h : a[c]? with
    | none => simp [h] at read
    | some old =>
      simp [h] at read
      subst xs
      rcases List.mem_cons.mp mem with rfl|oldmem
      · exact ⟨hr,hc⟩
      · exact ok _ _ h v oldmem
  · exact ok i xs (by simpa only [eq,if_false] using read) v mem

private theorem add_valid {rs : List Row} {a : Owners} (ok : Valid rs a) {r : Row} (hr : r∈rs) :
    Valid rs (add a r) := by
  have loop (cs : List Nat) (inc : ∀i∈cs,i∈r.kids) (acc : Owners) (ha : Valid rs acc) :
      Valid rs (cs.foldl (fun a i=>a.modify i (fun xs=>r::xs)) acc) := by
    induction cs generalizing acc with
    | nil => exact ha
    | cons c cs ih => exact ih (fun i h=>inc _ (List.mem_cons_of_mem _ h)) _ (one ha hr (inc c List.mem_cons_self))
  exact loop _ (fun _ h=>h) a ok

theorem valid (width : Nat) (rs : List Row) : Valid rs (owners width rs) := by
  have loop (ls : List Row) (inc : ∀r∈ls,r∈rs) (acc : Owners) (ha : Valid rs acc) :
      Valid rs (ls.foldl add acc) := by
    induction ls generalizing acc with
    | nil => exact ha
    | cons r ls ih => exact ih (fun v h=>inc _ (List.mem_cons_of_mem _ h)) _ (add_valid ha (inc r List.mem_cons_self))
  apply loop rs (fun _ h=>h)
  intro i xs read r mem
  rw [Array.getElem?_replicate] at read
  split at read
  · simp only [Option.some.injEq] at read
    subst xs
    contradiction
  · contradiction

theorem from_owners {rs : List Row} {a : Owners} (ok : Valid rs a) {c : Nat} {r : Row}
    (mem : r∈ownersAt a c) : r∈rs ∧ c∈r.kids := by
  cases h : a[c]? with
  | none => simp [ownersAt,h] at mem
  | some vs => exact ok _ _ h _ (by simpa [ownersAt,h] using mem)

def addOther (a : Table) (v : Nat) (m : Nat) (r : Row) :=
  if r.value=v then m else m ||| K19ReverseAncestors.get a r.index

def mask (a : Table) (o : Owners) (q : Row) :=
  q.kids.foldl (fun m c=>(ownersAt o c).foldl (addOther a q.value) m) 0

theorem mask_safe {W : Nat→Prop} {ls : List Row} {a : Table} {o : Owners} (q : Row)
    (safe : K19ReverseAncestors.Safe W a) (own : Valid ls o)
    (unique : ∀r∈ls,W r.index → ∀c∈r.kids,c∈q.kids → r.value=q.value)
    {i : Nat} (hit : (mask a o q).testBit i=true) : ¬W i := by
  intro wi
  have parents (c : Nat) (hc : c∈q.kids) (rs : List Row) (inc : ∀r∈rs,r∈ownersAt o c) (m : Nat)
      (clear : m.testBit i=false) : (rs.foldl (addOther a q.value) m).testBit i=false := by
    induction rs generalizing m with
    | nil => exact clear
    | cons r rs ih =>
      apply ih (fun x h=>inc _ (List.mem_cons_of_mem _ h)) _
      unfold addOther
      split
      next => exact clear
      next ne =>
        have no : (K19ReverseAncestors.get a r.index).testBit i ≠ true := by
          intro h
          obtain ⟨rmem,child⟩ := from_owners own (inc r List.mem_cons_self)
          exact ne (unique r rmem (K19ReverseAncestors.get_safe safe h wi) _ child hc)
        simp [Nat.testBit_or,clear,Bool.eq_false_iff.mpr no]
  have kids (cs : List Nat) (inc : ∀c∈cs,c∈q.kids) (m : Nat) (clear : m.testBit i=false) :
      (cs.foldl (fun m c=>(ownersAt o c).foldl (addOther a q.value) m) m).testBit i=false := by
    induction cs generalizing m with
    | nil => exact clear
    | cons c cs ih =>
      exact ih (fun x h=>inc _ (List.mem_cons_of_mem _ h)) _
        (parents c (inc c List.mem_cons_self) _ (fun _ h=>h) _ clear)
  have no:=kids q.kids (fun _ h=>h) 0 (by simp)
  exact Bool.false_ne_true (no.symm.trans hit)
end K19ReverseClashes
#print axioms K19ReverseClashes.mask_safe
