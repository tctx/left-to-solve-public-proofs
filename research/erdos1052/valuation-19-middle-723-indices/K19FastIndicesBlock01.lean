import K19FastIndexLookup
namespace Frozen11RangeFast
open K19Middle
set_option maxRecDepth 65000
set_option maxHeartbeats 0
def b1_0 : List (Nat × Nat) := [(42670, 562760384765253), (42848, 281608431737981), (45337, 281511424976642), (45381, 334191175547610)]
theorem b1_0_ok : b1_0.all verifiedPair = true := by decide +kernel
#print axioms b1_0_ok
def b1_1 : List (Nat × Nat) := [(46048, 562653973153128), (46226, 281555182774443), (50493, 281545700203750), (50537, 334231864760989)]
theorem b1_1_ok : b1_1.all verifiedPair = true := by decide +kernel
#print axioms b1_1_ok
def b1_2 : List (Nat × Nat) := [(50840, 544558744378425), (51204, 562722478695007), (55649, 281579979604015), (59027, 281526736020453)]
theorem b1_2_ok : b1_2.all verifiedPair = true := by decide +kernel
#print axioms b1_2_ok
def b1_3 : List (Nat × Nat) := [(59738, 562684575178015), (59916, 281570496198184), (60627, 562772038192592), (60805, 281614263177944)]
theorem b1_3_ok : b1_3.all verifiedPair = true := by decide +kernel
#print axioms b1_3_ok
def b1_4 : List (Nat × Nat) := [(64227, 334250043201615), (64530, 544588362227127), (64894, 562753084445823), (65072, 281604778617468)]
theorem b1_4_ok : b1_4.all verifiedPair = true := by decide +kernel
#print axioms b1_4_ok
def b1_5 : List (Nat × Nat) := [(65419, 544673012388096), (69339, 281595294376424), (70575, 544739328670645), (73064, 544551680176875)]
theorem b1_5_ok : b1_5.all verifiedPair = true := by decide +kernel
#print axioms b1_5_ok
def b1_6 : List (Nat × Nat) := [(75731, 544805653027487), (78220, 544617981686705), (79109, 544702636451688), (80362, 281479331150548)]
theorem b1_6_ok : b1_6.all verifiedPair = true := by decide +kernel
#print axioms b1_6_ok
def b1_7 : List (Nat × Nat) := [(84265, 544768956341094), (85518, 281513602470095), (86229, 562658325286770), (91385, 562726831358540)]
theorem b1_7_ok : b1_7.all verifiedPair = true := by decide +kernel
#print axioms b1_7_ok
def group1 := b1_0 ++ b1_1 ++ b1_2 ++ b1_3 ++ b1_4 ++ b1_5 ++ b1_6 ++ b1_7
theorem group1_ok : (group1.map Prod.fst).all (fun d=>Frozen11RangeFilter.selected.has (KeyTree.key d))=true := by
  apply transfer
  simp only [group1,List.all_append,b1_0_ok,b1_1_ok,b1_2_ok,b1_3_ok,b1_4_ok,b1_5_ok,b1_6_ok,b1_7_ok,Bool.and_self]
end Frozen11RangeFast
