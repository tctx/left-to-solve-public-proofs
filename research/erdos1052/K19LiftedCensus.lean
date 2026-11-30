import K19LeanCensus
import K19OuterArithmetic

/-! Transport the lightweight integer census to the original squarefree
supply theorem. All tables are generated from the same packed graph. -/
namespace K19LiftedCensus
open K19OuterSound
def tree : K19LeanCensus.Tree → Tree
 | .empty => .empty
 | .node l k v r => .node (tree l) k v (tree r)

def lift (d : K19LeanCensus.Data) : Data :=
  ⟨d.T,d.threshold,d.bmax,d.cmax,tree d.allow,tree d.factors,d.owned⟩

theorem keys_eq (t : K19LeanCensus.Tree) : keys (tree t)=K19LeanCensus.keys t := by
  induction t with
  | empty=>rfl
  | node l k v r il ir=>simp only [tree,keys,K19LeanCensus.keys,il,ir]

theorem lookup_eq (p : Nat) (t : K19LeanCensus.Tree) : lookup p (tree t)=K19LeanCensus.lookup p t := by
  induction t with
  | empty=>rfl
  | node l k v r il ir=>simp only [tree,lookup,K19LeanCensus.lookup,il,ir]

theorem basis_eq (d : K19LeanCensus.Data) : basis (lift d)=K19LeanCensus.basis d := by
  simp only [basis,kept,lift,K19LeanCensus.basis,K19LeanCensus.kept,keys_eq]

theorem hint_eq (d : K19LeanCensus.Data) (p : Nat) : factorHint (lift d) p=K19LeanCensus.factorHint d p := by
  simp only [factorHint,lift,K19LeanCensus.factorHint,lookup_eq] <;> rfl

theorem good_eq (d : K19LeanCensus.Data) (p : Nat) : good (lift d) p=K19LeanCensus.good d p := by
  simp only [good,K19LeanCensus.good,hint_eq]
  change (_ || _ || _ || !(Nat.beq (lookup p (tree d.allow)) 0) || _) = _
  rw [lookup_eq]
  rfl

theorem row_eq (d : K19LeanCensus.Data) (x i : Nat) : K19OuterFast.row (lift d) x i=K19LeanCensus.row d x i := by
  induction i generalizing x with
  | zero=>rfl
  | succ i ih=>simp only [K19OuterFast.row,K19LeanCensus.row,good_eq,ih] <;> rfl

theorem eligible_eq (d : K19LeanCensus.Data) (x : Nat) :
    K19OuterSorted.eligible (lift d) x=K19LeanCensus.eligible d x := by
  simp only [K19OuterSorted.eligible,K19LeanCensus.eligible,row_eq] <;> rfl

theorem families_eq (r : K19LeanCensus.Data) (L : List Nat) (c d : Nat) :
    K19OuterSorted.families (lift r) L c d=K19LeanCensus.families r L c d := by
  induction L generalizing c d with
  | nil=>exact eligible_eq _ _
  | cons p ps ih=>simp only [K19OuterSorted.families,K19LeanCensus.families,eligible_eq,ih]

theorem increasing_sound (p : Nat) (xs : List Nat) (h : K19LeanCensus.increasing p xs=true) :
    (p::xs).IsChain (·<·) := by
  induction xs generalizing p with
  | nil=>exact .singleton p
  | cons q xs ih =>
    obtain ⟨lt,rest⟩:=Bool.and_eq_true_iff.mp h
    exact .cons_cons (of_decide_eq_true lt) (ih q rest)

theorem checked (r : K19LeanCensus.Data) (big : 0<(r.T+1)/2)
    (order : K19LeanCensus.increasing 0 (K19LeanCensus.basis r)=true)
    (numeric : K19LeanCensus.result r=true) : certified (lift r)=true := by
  have ord : (0::basis (lift r)).IsChain (·<·) := by
    rw [basis_eq]
    exact increasing_sound _ _ order
  refine K19OuterSorted.certified_of_families (r:=lift r) ord big ?_
  rw [basis_eq,families_eq]
  exact numeric

theorem kept_eq (r : K19LeanCensus.Data) : kept (lift r) = K19LeanCensus.kept r := keys_eq r.allow
end K19LiftedCensus
#print axioms K19LiftedCensus.checked
