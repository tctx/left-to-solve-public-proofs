import K19FastIndexLookup
namespace Frozen11RangeFast
open K19Middle
set_option maxRecDepth 65000
set_option maxHeartbeats 0
def b2_0 : List (Nat × Nat) := [(91563, 281591641426332), (92799, 544732262126494), (94052, 281494640448817), (94096, 334171250100232)]
theorem b2_0_ok : b2_0.all verifiedPair = true := by decide +kernel
#print axioms b2_0_ok
def b2_1 : List (Nat × Nat) := [(97955, 544798585622954), (99208, 281528913632337), (99252, 334211936887602), (99919, 562688927548364)]
theorem b2_1_ok : b2_1.all verifiedPair = true := by decide +kernel
#print axioms b2_1_ok
def b2_2 : List (Nat × Nat) := [(100097, 281572674148554), (100808, 562776391239469), (102586, 281475679704771), (104186, 562669976600700)]
theorem b2_2_ok : b2_2.all verifiedPair = true := by decide +kernel
#print axioms b2_2_ok
def b2_3 : List (Nat × Nat) := [(105075, 562757437346092), (105253, 281606956833013), (107742, 281509950579739), (108631, 281553708148362)]
theorem b2_3_ok : b2_3.all verifiedPair = true := by decide +kernel
#print axioms b2_3_ok
def b2_4 : List (Nat × Nat) := [(109342, 562738484091068), (109520, 281597472518608), (109867, 544658881112008), (112898, 281544225627334)]
theorem b2_4_ok : b2_4.all verifiedPair = true := by decide +kernel
#print axioms b2_4_ok
def b2_5 : List (Nat × Nat) := [(112942, 334230114244377), (113245, 544555892289115), (113609, 562719531474376), (113787, 281587988523628)]
theorem b2_5_ok : b2_5.all verifiedPair = true := by decide +kernel
#print axioms b2_5_ok
def b2_6 : List (Nat × Nat) := [(118054, 281578504848062), (118401, 544622194311788), (118765, 562788044998264), (119290, 544706849731576)]
theorem b2_6_ok : b2_6.all verifiedPair = true := by decide +kernel
#print axioms b2_6_ok
def b2_7 : List (Nat × Nat) := [(123210, 281612788242434), (124446, 544773170133967), (126935, 544585509982695), (132091, 544651815611450)]
theorem b2_7_ok : b2_7.all verifiedPair = true := by decide +kernel
#print axioms b2_7_ok
def group2 := b2_0 ++ b2_1 ++ b2_2 ++ b2_3 ++ b2_4 ++ b2_5 ++ b2_6 ++ b2_7
theorem group2_ok : (group2.map Prod.fst).all (fun d=>Frozen11RangeFilter.selected.has (KeyTree.key d))=true := by
  apply transfer
  simp only [group2,List.all_append,b2_0_ok,b2_1_ok,b2_2_ok,b2_3_ok,b2_4_ok,b2_5_ok,b2_6_ok,b2_7_ok,Bool.and_self]
end Frozen11RangeFast
