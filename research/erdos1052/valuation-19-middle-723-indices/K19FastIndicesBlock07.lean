import K19FastIndexLookup
namespace Frozen11RangeFast
open K19Middle
set_option maxRecDepth 65000
set_option maxHeartbeats 0
def b7_0 : List (Nat × Nat) := [(318070, 281545631963225), (318114, 334231783750489), (318417, 544558612389286), (318781, 562722342303376)]
theorem b7_0_ok : b7_0.all verifiedPair = true := by decide +kernel
#print axioms b7_0_ok
def b7_1 : List (Nat × Nat) := [(318959, 281589395078119), (323226, 281579911355182), (326648, 334209270770158), (327315, 562684438795571)]
theorem b7_1_ok : b7_1.all verifiedPair = true := by decide +kernel
#print axioms b7_1_ok
def b7_2 : List (Nat × Nat) := [(327493, 281570427951649), (328204, 562771901788949), (331804, 334249962186709), (332107, 544588230230809)]
theorem b7_2_ok : b7_2.all verifiedPair = true := by decide +kernel
#print axioms b7_2_ok
def b7_3 : List (Nat × Nat) := [(332471, 562752948046774), (332649, 281604710362623), (332996, 544672880371261), (336916, 281595226123878)]
theorem b7_3_ok : b7_3.all verifiedPair = true := by decide +kernel
#print axioms b7_3_ok
def b7_4 : List (Nat × Nat) := [(338152, 544739196637737), (340641, 544551548189448), (343308, 544805520978502), (345797, 544617849683208)]
theorem b7_4_ok : b7_4.all verifiedPair = true := by decide +kernel
#print axioms b7_4_ok
def b7_5 : List (Nat × Nat) := [(346686, 544702504427673), (347939, 281479262926110), (351842, 544768824301004), (353095, 281513534237350)]
theorem b7_5_ok : b7_5.all verifiedPair = true := by decide +kernel
#print axioms b7_5_ok
def b7_6 : List (Nat × Nat) := [(353806, 562658188910688), (358295, 334234369036402), (358962, 562726694965854), (359140, 281591573174672)]
theorem b7_6_ok : b7_6.all verifiedPair = true := by decide +kernel
#print axioms b7_6_ok
def b7_7 : List (Nat × Nat) := [(361629, 281494572220668), (363229, 562707742746211), (365532, 544798453575682), (366785, 281528845395881)]
theorem b7_7_ok : b7_7.all verifiedPair = true := by decide +kernel
#print axioms b7_7_ok
def group7 := b7_0 ++ b7_1 ++ b7_2 ++ b7_3 ++ b7_4 ++ b7_5 ++ b7_6 ++ b7_7
theorem group7_ok : (group7.map Prod.fst).all (fun d=>Frozen11RangeFilter.selected.has (KeyTree.key d))=true := by
  apply transfer
  simp only [group7,List.all_append,b7_0_ok,b7_1_ok,b7_2_ok,b7_3_ok,b7_4_ok,b7_5_ok,b7_6_ok,b7_7_ok,Bool.and_self]
end Frozen11RangeFast
