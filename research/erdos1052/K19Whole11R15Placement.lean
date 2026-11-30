import K19Whole11R15Proof

namespace K19Middle.Frozen11.Whole15
set_option maxRecDepth 100000 in
theorem placed_root : K19WholeTrace.Checked I LiteralKeys.keys11 Coefficient.tree Indexed.table
    (rootState [true,true,true,true]) := by
  have atRoot : state0=rootState [true,true,true,true] := rfl
  exact atRoot ▸ node0

#print axioms placed_root
end K19Middle.Frozen11.Whole15
