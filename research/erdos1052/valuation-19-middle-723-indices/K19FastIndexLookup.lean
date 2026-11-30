import K19Partial11Ranges
import K19MiddleKeyTree
namespace Frozen11RangeFast
open K19Middle

def verifiedPair (r : Nat × Nat) : Bool :=
  KeyTree.key r.1 == r.2 && Frozen11RangeFilter.selected.has r.2

theorem transfer {L : List (Nat × Nat)} (all : L.all verifiedPair = true) :
    (L.map Prod.fst).all (fun d=>Frozen11RangeFilter.selected.has (KeyTree.key d))=true := by
  apply List.all_eq_true.mpr
  intro d mem
  obtain ⟨r,h,rfl⟩ := List.mem_map.mp mem
  have v := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all r h)
  rw [beq_iff_eq.mp v.1]
  exact v.2
end Frozen11RangeFast
