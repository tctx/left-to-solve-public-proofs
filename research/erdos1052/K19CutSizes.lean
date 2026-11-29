import K19LocalMasks

/-! Count the rows of a prefix from the encoded chunk lengths. This avoids
decoding the graph to determine where the unchecked suffix starts. -/
namespace K19CutSizes
open K19PoolDecoder K19ComputedMasks K19PrefixInventory K19LocalMasks K19ForwardMasks

private theorem step (a : Array Nat) (k s : Nat) (g : Array Row) :
    (rowChunk a k s g).size=g.size+k := by
  induction k generalizing s g with
  | zero => simp [rowChunk]
  | succ k ih => simp only [rowChunk,ih,Array.size_push]; omega

private theorem total (a : Array Nat) (cs : List (Nat×Nat)) (g : Array Row) :
    (assemble a cs g).size=g.size+count cs := by
  induction cs generalizing g with
  | nil => simp [assemble,count]
  | cons z rest ih =>
    change (assemble a rest (rowChunk a z.1 z.2 g)).size=_
    simp only [ih,step,count,List.map_cons,List.sum_cons,Nat.add_assoc]

theorem prefix_size (m : Nat) : (localRows m).size=count (chunks.take m) := by
  simp only [localRows,total,Array.size_empty,Nat.zero_add]

theorem full : omittedAbove 181 (10^16)=true := by
  have all : chunks.take 181=chunks := List.take_of_length_le (by decide +kernel)
  have eq : localRows 181=graph := by simp only [localRows,all,graph,assemble,forest]
  simp only [omittedAbove,eq,rows,←Array.length_toList,List.drop_length,List.all_nil]

theorem size8 : (localRows 2).size=96 := prefix_size 2 |>.trans (by decide +kernel)
theorem size11 : (localRows 8).size=384 := prefix_size 8 |>.trans (by decide +kernel)
theorem size13 : (localRows 26).size=1248 := prefix_size 26 |>.trans (by decide +kernel)
#print axioms full
end K19CutSizes
