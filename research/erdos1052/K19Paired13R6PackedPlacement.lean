import K19Paired13R6PackedProof
namespace K19Middle.Frozen13.Paired6
set_option maxRecDepth 200000
theorem placements :
    K19WholeTrace.Checked I LiteralKeys.keys13 Coefficient.tree Indexed.table
      (rootState [false,true,true,false]) ∧
    K19WholeTrace.Checked I LiteralKeys.keys13 Coefficient.tree Indexed.table
      (rootState [true,false,false,true]) := by
  have first : state0=rootState [false,true,true,false] := rfl
  have second : K19Paired.swap state0=rootState [true,false,false,true] := rfl
  obtain ⟨a,b⟩ := K19Paired.both node0
  exact ⟨first ▸ a,second ▸ b⟩
#print axioms placements
end K19Middle.Frozen13.Paired6
