import K19Whole11R7PackedProof

namespace K19Middle.Frozen11.Whole7
set_option maxRecDepth 100000 in
theorem placed_root : K19WholeTrace.Checked I LiteralKeys.keys11 Coefficient.tree Indexed.table
    (rootState [false,true,true,true]) := by
  have atRoot : state0=rootState [false,true,true,true] := rfl
  exact atRoot ▸ node0

#print axioms placed_root
end K19Middle.Frozen11.Whole7
