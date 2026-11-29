import K19JointRequests
namespace K19PrefixMasks
open K19ComputedMasks K19ForwardMasks JointListKernel K19JointRequests

private theorem one {base : Row→Bool} (r : Row) {m i : Nat} (hit : m.testBit i=true) :
    (write base m r).testBit i=true := by
  unfold write
  split
  next => simp only [Nat.testBit_or,hit,Bool.true_or]
  next => exact hit

private theorem keep (ls : List Row) (base : Row→Bool) {m i : Nat} (hit : m.testBit i=true) :
    (ls.foldl (write base) m).testBit i=true := by
  induction ls generalizing m with
  | nil => exact hit
  | cons r t ih => exact ih (one r hit)

theorem take_sound (n : Nat) (base : Row→Bool) {i : Nat}
    (hit : (build (rows.take n) base).testBit i=true) : (build rows base).testBit i=true := by
  have h := keep (rows.drop n) base hit
  simpa only [build,←List.foldl_append,List.take_append_drop] using h

def maskA (n v : Nat) := build (rows.take n) (above v)
def maskC (n i : Nat) := build (rows.take n) (clash (graph[i]!.value) (graph[i]!.kids))
def aboveMap (n : Nat) := aboveRequests.materialize (fun v _=>maskA n v)
def clashMap (n : Nat) := clashRequests.materialize (fun _ i=>maskC n i)

theorem transfer (q : Requests) {f g : Nat→Nat→Nat} (inc : ∀v j i,(f v j).testBit i=true → (g v j).testBit i=true)
    (v i : Nat) (hit : ((q.materialize f).get v).testBit i=true) :
    ((q.materialize g).get v).testBit i=true := by
  induction q with
  | nil => exact hit
  | node l k j r il ir =>
    simp only [Requests.materialize,MaskMap.get] at hit ⊢
    by_cases lt : v<k
    · simp only [lt,if_true] at hit ⊢
      exact il hit
    · by_cases eq : v=k
      · simp only [eq,Nat.lt_irrefl,if_false,if_true] at hit ⊢
        exact inc _ _ _ hit
      · simp only [lt,eq,if_false] at hit ⊢
        exact ir hit

theorem ancestor (n v i : Nat) (hit : ((aboveMap n).get v).testBit i=true) :
    (K19JointRequests.aboveMap.get v).testBit i=true :=
  transfer aboveRequests (fun _ _ _ h=>take_sound n _ h) v i hit

theorem conflicting (n v i : Nat) (hit : ((clashMap n).get v).testBit i=true) :
    (K19JointRequests.clashMap.get v).testBit i=true :=
  transfer clashRequests (fun _ _ _ h=>take_sound n _ h) v i hit

#print axioms ancestor
#print axioms conflicting
end K19PrefixMasks
