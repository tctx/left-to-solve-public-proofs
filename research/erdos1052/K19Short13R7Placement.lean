import K19Short13R7Proof

namespace K19Middle.Frozen13.Short7
set_option maxRecDepth 100000 in
theorem placed_root : Fragments.Closed I LiteralKeys.keys13
    (rootState [false,true,true,true]) := by
  have atRoot : state0 = rootState [false,true,true,true] := rfl
  exact atRoot ▸ node0

#print axioms placed_root
end K19Middle.Frozen13.Short7
