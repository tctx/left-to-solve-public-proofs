import K19LabelKernel

/-! A mixed shallow search can refer an exact side to a deeper certificate. -/
namespace K19SelfRangeKernel
open JointListKernel

def matchesSide (x : State) (s : Bool) (pair : List Nat × List Nat) : Bool :=
  pair.1.all (x.must s).contains && (x.may s).all (fun l=>pair.2.contains l.value || (x.must (!s)).contains l.value)

inductive Tree where
  | done (k : Trace)
  | outer (s : Bool) (i : Nat)
  | clash (s : Bool) (p : Nat) (r : Bool) (v c : Nat)
  | missing (s : Bool) (p c : Nat)
  | forbid (s : Bool) (p : Nat) (k : Tree)
  | split (p : Nat) (a b c : Tree)
  | group (l r : Tree)

def check (children : Nat → List Nat) (rows : Bool → Nat → Option (List Nat × List Nat)) (terminal : State → Trace → Bool) (I : Input)
    (x : State) (gs : List (List Nat)) : Tree → Bool
  | .done k => terminal x k
  | .outer s i => ((rows s i).map (matchesSide x s)).getD false
  | .clash s p r v c => (x.must s).contains p && (x.must r).contains v &&
    (children p).contains c && (children v).contains c && p != v
  | .missing s p c => (x.must s).contains p && (children p).contains c &&
    (!(x.may s).any (fun l=>l.value==c) || (x.must (!s)).contains c)
  | .forbid s p k => highHit (I.high s) ((x.must s).insert p) && check children rows terminal I (K19LabelKernel.forbid I x s p) gs k
  | .split p a b c =>
    check children rows terminal I (K19LabelKernel.skipLabel I x p) gs a && check children rows terminal I (K19LabelKernel.select I x false p) gs b &&
      check children rows terminal I (K19LabelKernel.select I x true p) gs c
  | .group l r => match gs with
    | [] => false
    | g::rest => check children rows terminal I (K19LabelKernel.group I false x g) rest l && check children rows terminal I (K19LabelKernel.group I true x g) rest r

end K19SelfRangeKernel
