import K19Short13R0Proof

namespace K19Middle.Frozen13.Short0
set_option maxRecDepth 100000 in
theorem placed_root : Fragments.Closed I LiteralKeys.keys13
    (rootState [false,false,false,false]) := by
  have atRoot : state0 = rootState [false,false,false,false] := rfl
  exact atRoot ▸ node0

#print axioms placed_root
end K19Middle.Frozen13.Short0
