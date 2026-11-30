import K19Paired13R4Proof
namespace K19Middle.Frozen13.Paired4
set_option maxRecDepth 200000
theorem placements :
    K19WholeTrace.Checked I LiteralKeys.keys13 Coefficient.tree Indexed.table
      (rootState [false,true,false,false]) ∧
    K19WholeTrace.Checked I LiteralKeys.keys13 Coefficient.tree Indexed.table
      (rootState [true,false,true,true]) := by
  have first : state0=rootState [false,true,false,false] := rfl
  have second : K19Paired.swap state0=rootState [true,false,true,true] := rfl
  obtain ⟨a,b⟩ := K19Paired.both node0
  exact ⟨first ▸ a,second ▸ b⟩
#print axioms placements
end K19Middle.Frozen13.Paired4
