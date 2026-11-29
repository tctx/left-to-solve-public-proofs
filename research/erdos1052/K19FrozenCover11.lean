import K19Frozen11
import K19FourPlacements
namespace K19Middle.Frozen11
open JointListKernel Fragments
theorem cover_of_roots (closed : ∀ a b c d : Bool,
    Closed I LiteralKeys.keys11 (rootState [a,b,c,d])) :
    ∃tr, K19Middle.cover I LiteralKeys.keys11 (empty I.pool) Joint11.groups tr=true :=
  four I LiteralKeys.keys11 [3,5,19] [7,223,1783] [31,991] [4111] closed
#print axioms cover_of_roots
end K19Middle.Frozen11
