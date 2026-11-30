import K19Paired11R5PackedProof
namespace K19Middle.Frozen11.Paired5
set_option maxRecDepth 200000
theorem placements :
    K19WholeTrace.Checked I LiteralKeys.keys11 Coefficient.tree Indexed.table
      (rootState [false,true,false,true]) ∧
    K19WholeTrace.Checked I LiteralKeys.keys11 Coefficient.tree Indexed.table
      (rootState [true,false,true,false]) := by
  have first : state0=rootState [false,true,false,true] := rfl
  have second : K19Paired.swap state0=rootState [true,false,true,false] := rfl
  obtain ⟨a,b⟩ := K19Paired.both node0
  exact ⟨first ▸ a,second ▸ b⟩
#print axioms placements
end K19Middle.Frozen11.Paired5
