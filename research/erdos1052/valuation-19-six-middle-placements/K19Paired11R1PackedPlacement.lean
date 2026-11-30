import K19Paired11R1PackedProof
namespace K19Middle.Frozen11.Paired1
set_option maxRecDepth 200000
theorem placements :
    K19WholeTrace.Checked I LiteralKeys.keys11 Coefficient.tree Indexed.table
      (rootState [false,false,false,true]) ∧
    K19WholeTrace.Checked I LiteralKeys.keys11 Coefficient.tree Indexed.table
      (rootState [true,true,true,false]) := by
  have first : state0=rootState [false,false,false,true] := rfl
  have second : K19Paired.swap state0=rootState [true,true,true,false] := rfl
  obtain ⟨a,b⟩ := K19Paired.both node0
  exact ⟨first ▸ a,second ▸ b⟩
#print axioms placements
end K19Middle.Frozen11.Paired1
