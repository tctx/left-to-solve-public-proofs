import K19Short13R15Proof

namespace K19Middle.Frozen13.Short15
set_option maxRecDepth 100000 in
theorem placed_root : Fragments.Closed I LiteralKeys.keys13
    (rootState [true,true,true,true]) := by
  have atRoot : state0 = rootState [true,true,true,true] := rfl
  exact atRoot ▸ node0

#print axioms placed_root
end K19Middle.Frozen13.Short15
