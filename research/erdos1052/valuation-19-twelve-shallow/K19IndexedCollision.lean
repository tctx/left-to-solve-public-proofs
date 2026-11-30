import K19CoefficientTrace

namespace K19Middle.IndexedCollision
open JointListKernel Bits Eager Fragments

inductive Index where
  | empty
  | node (value index : Nat) (left right : Index)

def lookup (v : Nat) : Index → Nat
  | .empty => 0
  | .node w i l r => if v=w then i else if v<w then lookup v l else lookup v r

def agrees (t : Index) (ls : List Label) :=
  ls.all (fun l=>lookup l.value t==l.index)

def invalid (t : Index) (x : Snapshot) (s : Bool) :=
  (x.toBits.required s).any fun v=> !(x.toBits.allowed s).testBit (lookup v t)

theorem invalid_sound {I : Input} (t : Index) (h : agrees t I.pool=true)
    (x : Snapshot) (s : Bool) (hit : invalid t x s=true) :
    collision (toState I x.toBits) s=true := by
  obtain ⟨v,hv,no⟩ := List.any_eq_true.mp hit
  apply List.any_eq_true.mpr
  refine ⟨v,hv,?_⟩
  simp only [Bool.not_eq_true'] at no ⊢
  apply List.any_eq_false.mpr
  intro l hl
  obtain ⟨mem,yes⟩ := List.mem_filter.mp hl
  have valid := beq_iff_eq.mp (List.all_eq_true.mp h l mem)
  by_cases e : l.value=v
  · rw [←e,valid] at no
    simp [no] at yes
  · simpa using e

def replay (I : Input) (ks : Keys) (tree : K19Coefficient.Tree) (t : Index) (x : Snapshot) : K19Middle.Trace → Bool
  | .close => K19Coefficient.close I tree ks x
  | .invalid s => invalid t x s
  | .split v a b c =>
    replay I ks tree t (next I x v none) a &&
    replay I ks tree t (next I x v (some false)) b &&
    replay I ks tree t (next I x v (some true)) c

theorem certified (I : Input) (ks : Keys) (shape : K19Coefficient.Shape) (t : Index)
    (pool : K19Coefficient.items shape=I.pool) (table : agrees t I.pool=true)
    (ht : 2≤I.cutoff) (pos : 0<I.capD) (more : I.capD≤I.capN)
    (x : Snapshot) (tr : K19Middle.Trace)
    (ok : replay I ks (K19Coefficient.annotate I.cutoff shape) t x tr=true) : Closed I ks x := by
  induction tr generalizing x with
  | close => exact K19Coefficient.closed I shape ks x pool ht pos more ok
  | invalid s => exact ⟨.invalid s,invalid_sound t table x s ok⟩
  | split v a b c ia ib ic =>
    obtain ⟨⟨ha,hb⟩,hc⟩ := (by simpa only [replay,Bool.and_eq_true] using ok : (_ ∧ _) ∧ _)
    exact branch I ks x v (ia _ ha) (ib _ hb) (ic _ hc)
#print axioms certified
end K19Middle.IndexedCollision
