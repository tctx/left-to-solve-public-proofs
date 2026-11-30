import K19ShallowBulk
namespace Official1783Nineteen.Shallow
open JointListKernel JointSearch K19Middle JointListedMask
open private JointListed1783.indexMap from JointListed1783

private theorem common : Frozen13.pool=big := by rfl
set_option maxRecDepth 100000 in
private theorem pref : Frozen11.pool=big.take 369 := by rfl
set_option maxRecDepth 100000 in
private theorem projection11 : Frozen11.pool.map Label.value=Arm1783.cutPool (10^11) := by decide +kernel

theorem both
    (a : Rows (aboveRow big graph JointListed1783.indexMap) A=true)
    (c : Rows (clashRow big graph JointListed1783.indexMap) C=true)
    (u : ∃tr, cover Frozen11.I LiteralKeys.keys11 (empty Frozen11.pool) Joint11.groups tr=true)
    (v : ∃tr, cover Frozen13.I LiteralKeys.keys13 (empty Frozen13.pool) Joint13.groups tr=true) :
    Rejects LiteralKeys.keys11 ∧ Rejects LiteralKeys.keys13 := by
  constructor
  · apply cutoff a c u (by decide) (by decide) (by decide) JointClosedCut.smooth_100000000000 projection11
    · intro l h
      change l∈Frozen11.pool at h
      rw [pref] at h
      exact List.mem_of_mem_take h
    · exact fun _ _ h=>Shared.ancestry h
    · exact fun _ _ h=>Shared.conflicts h
  · apply cutoff a c v (by decide) (by decide) (by decide) JointClosedCut.smooth_10000000000000
    · exact JointListed1783.projected10000000000000
    · exact fun _ h=>common ▸ h
    · exact fun _ _ h=>K19MaskProjection.hit_trim 1240 Frozen13.above (Shared.bigLabels _ h)
    · exact fun _ _ h=>K19MaskProjection.hit_trim 1240 Frozen13.clash (Shared.bigLabels _ h)
#print axioms both
end Official1783Nineteen.Shallow
