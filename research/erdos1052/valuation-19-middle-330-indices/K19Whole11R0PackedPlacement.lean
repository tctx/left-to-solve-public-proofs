import K19Whole11R0PackedProof

namespace K19Middle.Frozen11.Whole0
set_option maxRecDepth 100000 in
theorem placed_root : K19WholeTrace.Checked I LiteralKeys.keys11 Coefficient.tree Indexed.table
    (rootState [false,false,false,false]) := by
  have atRoot : state0=rootState [false,false,false,false] := rfl
  exact atRoot ▸ node0

#print axioms placed_root
end K19Middle.Frozen11.Whole0
