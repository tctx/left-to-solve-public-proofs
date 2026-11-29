import K19CoefficientTrace

namespace K19Coefficient
open JointListKernel

def chain : List Label → Shape
  | [] => .nil
  | [l] => .tip l
  | a::b::ls => .fork (.tip a) (chain (b::ls))

theorem chain_items (ls : List Label) : items (chain ls)=ls := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    cases ls with
    | nil => rfl
    | cons b tail => simp only [chain,items,List.singleton_append,ih]

def build : Nat → List Label → Shape
  | 0,ls => chain ls
  | _+1,[] => .nil
  | _+1,[l] => .tip l
  | k+1,a::b::ls =>
    let xs := a::b::ls
    let i := xs.length/2
    .fork (build k (xs.take i)) (build k (xs.drop i))

theorem build_items (k : Nat) (ls : List Label) : items (build k ls)=ls := by
  induction k generalizing ls with
  | zero => exact chain_items ls
  | succ k ih =>
    cases ls with
    | nil => rfl
    | cons a xs =>
      cases xs with
      | nil => rfl
      | cons b tail => simp only [build,items,ih,List.take_append_drop]

theorem verify (I : Input) (ks : K19Middle.Keys) (levels depth : Nat)
    (ht : 2≤I.cutoff) (pos : 0<I.capD) (more : I.capD≤I.capN)
    (x : K19Middle.Eager.Snapshot) (tr : K19Middle.Trace)
    (ok : replay I ks (annotate I.cutoff (build levels I.pool)) (K19SparsePool.build depth I.pool) x tr=true) :
    K19Middle.Fragments.Closed I ks x :=
  certificate I ks _ depth (build_items levels I.pool) ht pos more x tr ok
#print axioms verify
end K19Coefficient
