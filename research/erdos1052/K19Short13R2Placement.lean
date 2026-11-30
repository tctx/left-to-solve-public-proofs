import K19Short13R2Proof

namespace K19Middle.Frozen13.Short2
set_option maxRecDepth 100000 in
theorem placed_root : Fragments.Closed I LiteralKeys.keys13
    (rootState [false,false,true,false]) := by
  have atRoot : state0 = rootState [false,false,true,false] := rfl
  exact atRoot ▸ node0

#print axioms placed_root
end K19Middle.Frozen13.Short2
