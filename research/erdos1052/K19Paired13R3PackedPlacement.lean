import K19Paired13R3PackedProof
namespace K19Middle.Frozen13.Paired3
set_option maxRecDepth 200000
theorem placements :
    K19WholeTrace.Checked I LiteralKeys.keys13 Coefficient.tree Indexed.table
      (rootState [false,false,true,true]) ∧
    K19WholeTrace.Checked I LiteralKeys.keys13 Coefficient.tree Indexed.table
      (rootState [true,true,false,false]) := by
  have first : state0=rootState [false,false,true,true] := rfl
  have second : K19Paired.swap state0=rootState [true,true,false,false] := rfl
  obtain ⟨a,b⟩ := K19Paired.both node0
  exact ⟨first ▸ a,second ▸ b⟩
#print axioms placements
end K19Middle.Frozen13.Paired3
