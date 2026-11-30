import K19Whole13R14PackedProof

namespace K19Middle.Frozen13.Whole14
set_option maxRecDepth 100000 in
theorem placed_root : K19WholeTrace.Checked I LiteralKeys.keys13 Coefficient.tree Indexed.table
    (rootState [true,true,true,false]) := by
  have atRoot : state0=rootState [true,true,true,false] := rfl
  exact atRoot ▸ node0

#print axioms placed_root
end K19Middle.Frozen13.Whole14
