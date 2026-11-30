import K19ShallowFourPhysical
import K19CoeffBlocks67036
import K19CoeffBlocks97999
import K19CoeffBlocks209759
import K19CoeffBlocks215528
import K19CoeffBlocks270244
import K19CoeffBlocks300477
import K19CoeffBlocks313803
import K19CoeffBlocks488928
/-! All twelve indices whose 1783 residual tape closes at the shallow cutoff. -/
namespace K19ShallowCases
open K19ShallowGeneral K19FrozenPrefix
theorem physical67036 : Rejected 67036 := by
  intro a e P T pr bal mandatory sub closure near
  exact reject_at (d:=67036) (lo:=input67036.low) (hi:=input67036.high)
    K19CoeffBlocks67036.checked width67036 pr bal mandatory sub closure near
theorem physical97999 : Rejected 97999 := by
  intro a e P T pr bal mandatory sub closure near
  exact reject_at (d:=97999) (lo:=input97999.low) (hi:=input97999.high)
    K19CoeffBlocks97999.checked width97999 pr bal mandatory sub closure near
theorem physical209759 : Rejected 209759 := by
  intro a e P T pr bal mandatory sub closure near
  exact reject_at (d:=209759) (lo:=input209759.low) (hi:=input209759.high)
    K19CoeffBlocks209759.checked width209759 pr bal mandatory sub closure near
theorem physical215528 : Rejected 215528 := by
  intro a e P T pr bal mandatory sub closure near
  exact reject_at (d:=215528) (lo:=input215528.low) (hi:=input215528.high)
    K19CoeffBlocks215528.checked width215528 pr bal mandatory sub closure near
theorem physical270244 : Rejected 270244 := by
  intro a e P T pr bal mandatory sub closure near
  exact reject_at (d:=270244) (lo:=input270244.low) (hi:=input270244.high)
    K19CoeffBlocks270244.checked width270244 pr bal mandatory sub closure near
theorem physical300477 : Rejected 300477 := by
  intro a e P T pr bal mandatory sub closure near
  exact reject_at (d:=300477) (lo:=input300477.low) (hi:=input300477.high)
    K19CoeffBlocks300477.checked width300477 pr bal mandatory sub closure near
theorem physical313803 : Rejected 313803 := by
  intro a e P T pr bal mandatory sub closure near
  exact reject_at (d:=313803) (lo:=input313803.low) (hi:=input313803.high)
    K19CoeffBlocks313803.checked width313803 pr bal mandatory sub closure near
theorem physical488928 : Rejected 488928 := by
  intro a e P T pr bal mandatory sub closure near
  exact reject_at (d:=488928) (lo:=input488928.low) (hi:=input488928.high)
    K19CoeffBlocks488928.checked width488928 pr bal mandatory sub closure near
def shallowIndices : List ℕ := [65739,67036,69686,97999,209759,215528,270244,300477,312069,313803,488928,518130]
theorem shallow_complete (d : ℕ) (mem : d∈shallowIndices) : Rejected d := by
  simp only [shallowIndices,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact first_four 65739 (by decide)
  · exact physical67036
  · exact first_four 69686 (by decide)
  · exact physical97999
  · exact physical209759
  · exact physical215528
  · exact physical270244
  · exact physical300477
  · exact first_four 312069 (by decide)
  · exact physical313803
  · exact physical488928
  · exact first_four 518130 (by decide)
end K19ShallowCases
#print axioms K19ShallowCases.shallow_complete
