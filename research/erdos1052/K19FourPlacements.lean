import K19FragmentCover
namespace K19Middle.Fragments
open JointListKernel Bits Shape Eager

def placed (I : Input) (groups : List (List Nat)) (sides : List Bool) :=
  (sides.zip groups).foldl (fun x z => store (clusterB I z.1 x.toBits z.2)) (store (initial I))

theorem four (I : Input) (keys : Keys) (g h j k : List Nat)
    (roots : ∀ a b c d : Bool, Closed I keys (placed I [g,h,j,k] [a,b,c,d])) :
    ∃ tr, cover I keys (empty I.pool) [g,h,j,k] tr=true := by
  apply certificate
  repeat' constructor <;> first | exact roots _ _ _ _ | skip

#print axioms four
end K19Middle.Fragments
