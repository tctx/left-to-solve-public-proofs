import K19FineNumbers
namespace Official1783Nineteen
open K19FineTransport
/-- The 21 indices specified in the reduction are exactly the lookup keys of the fine boxes. -/
def fineIndices : List Nat := [65739,67036,69686,78904,97999,160155,209759,215528,235566,237183,264910,270244,300477,311705,312069,313803,325146,407535,433777,488928,518130]

theorem fine_keys : ∀ d, d∈fineIndices ↔ ∃z∈boxes,z.1=d := by
  have same : boxes.map Prod.fst = fineIndices := by rfl
  intro d
  rw [←same]
  exact List.mem_map

#print axioms fine_keys
end Official1783Nineteen
