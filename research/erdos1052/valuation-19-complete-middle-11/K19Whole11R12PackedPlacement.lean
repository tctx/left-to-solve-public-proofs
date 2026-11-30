import K19Whole11R12PackedProof

namespace K19Middle.Frozen11.Whole12
set_option maxRecDepth 100000 in
theorem placed_root : K19WholeTrace.Checked I LiteralKeys.keys11 Coefficient.tree Indexed.table
    (rootState [true,true,false,false]) := by
  have atRoot : state0=rootState [true,true,false,false] := rfl
  exact atRoot ▸ node0

#print axioms placed_root
end K19Middle.Frozen11.Whole12
