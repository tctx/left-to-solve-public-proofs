import K19Physical
import K19RegistryKeys
import K19Cut8Assignment
import K19DirectPartitionReplay
namespace Official1783Nineteen
open Finset JointSearch K19Middle K19FineTransport

theorem physical_index {P T a e d} (actual : Physical P T a e d) : d∈Cut8.remaining := by
  apply K19Middle.Cut8.actual_partition (F:=fibreSide P T) actual.primes actual.balance actual.required _ _ _ _ actual.pos actual.upper _
  · intro s
    cases s <;> simp [fibreSide,sdiff_subset,actual.subset]
  · intro s
    cases s
    · exact sdiff_disjoint
    · exact disjoint_sdiff
  · intro p hp
    by_cases ht : p∈T
    · exact ⟨true,ht⟩
    · exact ⟨false,mem_sdiff.mpr ⟨hp,ht⟩⟩
  · intro s p hp q hq hd
    cases s
    · exact mem_sdiff.mpr ⟨hq,fun ht=>(mem_sdiff.mp hp).2 ((actual.closure p (mem_sdiff.mp hp).1 q hq hd).mpr ht)⟩
    · exact (actual.closure p (actual.subset hp) q hq hd).mp hp
  · intro s
    have h := actual.near s
    have rad : radius≤JointSearch.radius := by norm_num [radius,JointSearch.radius]
    cases s <;> simp only [Bool.false_eq_true,if_false,if_true] at h ⊢ <;>
      exact ⟨(sub_le_sub_left rad _).trans_lt h.1,h.2.trans_le (add_le_add (le_refl _) rad)⟩

theorem bulk {P T a e d} (p : Physical P T a e d) (outside : d∉fineIndices)
    (eleven : Rejects LiteralKeys.keys11) (thirteen : Rejects LiteralKeys.keys13) : False := by
  rcases DirectRemaining.classified (physical_index p) with (left|right)|last
  · exact eleven p left
  · exact thirteen p right
  · exact outside ((fine_keys d).mpr last)

theorem residual {P T a e d} (p : Physical P T a e d) (inside : d∈fineIndices)
    (fine : FineRejects) : False := by
  obtain ⟨z,h,eq⟩ := (fine_keys d).mp inside
  exact fine p z h eq
#print axioms bulk
#print axioms residual
end Official1783Nineteen
