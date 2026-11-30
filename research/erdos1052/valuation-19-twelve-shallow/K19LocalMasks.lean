import K19PrefixInventory
import K19PrefixMasks

/-! Compute middle-cut pruning tables from only the required encoded chunks.
Each marked bit transfers to the full graph without evaluating that graph. -/
namespace K19LocalMasks
open K19ComputedMasks K19ForwardMasks K19JointRequests K19PrefixInventory JointListKernel

def labelsAt (m T : Nat) := (((localRows m).toList.map (fun r=> (⟨r.index,r.value⟩ : Label))).filter
  (fun l=>decide (l.value≤T)))
def localA (m v : Nat) := build (localRows m).toList (above v)
def localC (m i : Nat) :=
  match (localRows m)[i]? with
  | some r => build (localRows m).toList (clash r.value r.kids)
  | none => 0
def aMap (m : Nat) := aboveRequests.materialize (fun v _=>localA m v)
def cMap (m : Nat) := clashRequests.materialize (fun _ i=>localC m i)

private theorem prefix_eq (m : Nat) : rows.take (localRows m).size=(localRows m).toList := by
  obtain ⟨tail,h⟩ := local_extends m
  unfold rows
  rw [h,Array.toList_append,←Array.length_toList]
  simp

private theorem high_entry (m i : Nat) {r : Row} (found : (localRows m)[i]?=some r) : graph[i]! = r := by
  obtain ⟨tail,h⟩ := local_extends m
  obtain ⟨low,eq⟩ := getElem?_eq_some_iff.mp found
  rw [h,getElem!_pos _ i (by simp; omega : i<((localRows m)++tail).size),Array.getElem_append_left low,eq]

theorem a_safe (m v i : Nat) (hit : ((aMap m).get v).testBit i=true) :
    (K19JointRequests.aboveMap.get v).testBit i=true := by
  apply K19PrefixMasks.transfer aboveRequests _ v i hit
  intro k j z h
  apply K19PrefixMasks.take_sound (localRows m).size
  simpa only [prefix_eq,localA] using h

theorem c_safe (m v i : Nat) (hit : ((cMap m).get v).testBit i=true) :
    (K19JointRequests.clashMap.get v).testBit i=true := by
  apply K19PrefixMasks.transfer clashRequests _ v i hit
  intro k j z h
  change (localC m j).testBit z=true at h
  unfold localC at h
  split at h
  next r yes =>
    change (build rows (clash (graph[j]!.value) (graph[j]!.kids))).testBit z=true
    rw [high_entry m j yes]
    apply K19PrefixMasks.take_sound (localRows m).size
    simpa only [prefix_eq] using h
  next => simp at h

def omittedAbove (m T : Nat) := (rows.drop (localRows m).size).all (fun r=>decide (T<r.value))

theorem pool_eq (m T : Nat) (ok : omittedAbove m T=true) :
    labelsAt m T=labels.filter (fun l=>decide (l.value≤T)) := by
  have pieces := List.take_append_drop (localRows m).size rows
  rw [prefix_eq] at pieces
  unfold labelsAt labels
  rw [←pieces,List.map_append,List.filter_append]
  suffices (((rows.drop (localRows m).size).map (fun r=>(⟨r.index,r.value⟩ : Label))).filter
      (fun l=>decide (l.value≤T)))=[] by simp only [this,List.append_nil]
  apply List.filter_eq_nil_iff.mpr
  intro l hl
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
  have gt := of_decide_eq_true (List.all_eq_true.mp ok r hr)
  simp [Nat.not_le_of_gt gt]

#print axioms a_safe
#print axioms c_safe
#print axioms pool_eq
end K19LocalMasks
