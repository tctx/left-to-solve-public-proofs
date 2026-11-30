import K19PhysicalTotal
import K19WholePlacementBridge
import K19RealizedGraph

namespace Official1783Nineteen
open Finset JointSearch JointListKernel K19Middle K19Middle.Fragments

theorem physical_mixed_cut {I : Input} {ks : Keys}
    (represented : ∀{P T a e d}, Physical P T a e d → PhysicalGraph.Realized I (fibreSide P T) d)
    (shape : K19Coefficient.Shape) (idx : IndexedCollision.Index)
    (pool : K19Coefficient.items shape=I.pool) (table : IndexedCollision.agrees idx I.pool=true)
    (ht : 2≤I.cutoff) (den : 0<I.capD) (more : I.capD≤I.capN)
    (smooth : ∀{L : Finset ℕ}, (∀v∈L,I.cutoff<v) →
      (∀v∈L,∃k j:ℕ,1≤k ∧ v+1=2^k*257^j) → (∏v∈L,JointClosedCut.B v)≤(I.capN:ℚ)/I.capD)
    (cert : ∀a b c d, Closed I ks (K19WholeTrace.root I a b c d) ∨
      ∃tr, K19WholeTrace.run I ks (K19Coefficient.annotate I.cutoff shape) idx
        (K19WholeTrace.root I a b c d) tr=true) : Rejects ks := by
  intro P T a e d actual
  obtain ⟨w,sides,start,assigned⟩ := represented actual
  have total := total_of_balance actual w sides ht den smooth
  exact K19WholeTrace.mixed_placements w total start assigned shape idx pool table ht den more cert

#print axioms physical_mixed_cut
end Official1783Nineteen
