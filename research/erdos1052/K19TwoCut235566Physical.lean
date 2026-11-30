import K19FiveFullChecks
import K19RangePhysical235566
import K19RangeProjectedPhysical
import K19SharpShallowCap
namespace K19TwoCut235566
open Finset JointSearch JointListKernel JointOuterInventory Official1783Nineteen
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem excluded {P T : Finset ℕ} {a e : ℕ} (act : Physical P T a e 235566) : False := by
  refine range_reject (I:=input) act (by decide) (by decide) K19SharpShallowCap.smooth_10000000000000
    ?_ JointListed1783.children JointSearch.Arm1783.edge_prime ?_ ?_ (by decide +kernel) (K19RangeRows.fetch table) tree ?_ accepted
  · intro p hp le
    change p∈K19FrozenPrefix.pool.map Label.value
    rw [K19ShallowMask.pool_eq,JointListed1783.projected10000000000000]
    simpa only [JointSearch.Arm1783.cutPool,JointSearch.Arm1783.pool_eq,atCut] using balance_coverage .present1783 act.primes act.balance act.required (show 10000000000000≤(data .present1783).T by decide) p hp le
  · exact K19ShallowMask.above_sound
  · exact K19ShallowMask.clash_sound
  · intro s i pair hit F sub closed window range
    have mem := K19RangeRows.found table hit
    simp only [table,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h | h | h | h | h | h
    · obtain ⟨hs,hk,hu⟩ := K19RangeRows.Row.mk.inj (show K19RangeRows.Row.mk s pair.1 pair.2 = row0 from h)
      subst s
      rw [hk,hu] at range
      exact K19RangePhysical235566.state0 act.primes act.balance sub closed range.1 range.2 window
    · obtain ⟨hs,hk,hu⟩ := K19RangeRows.Row.mk.inj (show K19RangeRows.Row.mk s pair.1 pair.2 = row1 from h)
      subst s
      rw [hk,hu] at range
      exact K19RangePhysical235566.state1 act.primes act.balance sub closed range.1 range.2 window
    · obtain ⟨hs,hk,hu⟩ := K19RangeRows.Row.mk.inj (show K19RangeRows.Row.mk s pair.1 pair.2 = row2 from h)
      subst s
      rw [hk,hu] at range
      exact K19RangePhysical235566.state2 act.primes act.balance sub closed range.1 range.2 window
    · obtain ⟨hs,hk,hu⟩ := K19RangeRows.Row.mk.inj (show K19RangeRows.Row.mk s pair.1 pair.2 = row3 from h)
      subst s
      rw [hk,hu] at range
      exact K19RangePhysical235566.state3 act.primes act.balance sub closed range.1 range.2 window
    · obtain ⟨hs,hk,hu⟩ := K19RangeRows.Row.mk.inj (show K19RangeRows.Row.mk s pair.1 pair.2 = row4 from h)
      subst s
      rw [hk,hu] at range
      exact K19RangePhysical235566.state4 act.primes act.balance sub closed range.1 range.2 window
    · obtain ⟨hs,hk,hu⟩ := K19RangeRows.Row.mk.inj (show K19RangeRows.Row.mk s pair.1 pair.2 = row5 from h)
      subst s
      rw [hk,hu] at range
      exact K19RangePhysical235566.state5 act.primes act.balance sub closed range.1 range.2 window
#print axioms excluded
end K19TwoCut235566
