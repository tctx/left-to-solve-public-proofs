import K19FastIndexLookup
namespace Frozen11RangeFast
open K19Middle
set_option maxRecDepth 65000
set_option maxHeartbeats 0
def b3_0 : List (Nat × Nat) := [(132980, 544736475635537), (134233, 281496817812443), (138136, 544802799645009), (139389, 281531091261066)]
theorem b3_0_ok : b3_0.all verifiedPair = true := by decide +kernel
#print axioms b3_0_ok
def b3_1 : List (Nat × Nat) := [(141514, 544699783608753), (142767, 281477856921735), (144367, 562674328858129), (146670, 544766103150813)]
theorem b3_1_ok : b3_1.all verifiedPair = true := by decide +kernel
#print axioms b3_1_ok
def b3_2 : List (Nat × Nat) := [(147923, 281512128061789), (147967, 334192010202373), (148634, 562655378402138), (148812, 281555885968876)]
theorem b3_2_ok : b3_2.all verifiedPair = true := by decide +kernel
#print axioms b3_2_ok
def b3_3 : List (Nat × Nat) := [(149523, 562742836878403), (153079, 281546403374501), (153123, 334232699517375), (153790, 562723884115113)]
theorem b3_3_ok : b3_3.all verifiedPair = true := by decide +kernel
#print axioms b3_3_ok
def b3_4 : List (Nat × Nat) := [(153968, 281590166609302), (156457, 281493166139823), (158057, 562704931990137), (158235, 281580682860380)]
theorem b3_4_ok : b3_4.all verifiedPair = true := by decide +kernel
#print axioms b3_4_ok
def b3_5 : List (Nat × Nat) := [(161613, 281527439143839), (161960, 544523424287055), (162324, 562685980503455), (162502, 281571199430863)]
theorem b3_5_ok : b3_5.all verifiedPair = true := by decide +kernel
#print axioms b3_5_ok
def b3_6 : List (Nat × Nat) := [(163213, 562773443736474), (163391, 281614966519933), (166769, 281561716320742), (167116, 544589722356609)]
theorem b3_6_ok : b3_6.all verifiedPair = true := by decide +kernel
#print axioms b3_6_ok
def b3_7 : List (Nat × Nat) := [(167480, 562754489942368), (167658, 281605481935769), (168005, 544674372728995), (170191, 334187674949766)]
theorem b3_7_ok : b3_7.all verifiedPair = true := by decide +kernel
#print axioms b3_7_ok
def group3 := b3_0 ++ b3_1 ++ b3_2 ++ b3_3 ++ b3_4 ++ b3_5 ++ b3_6 ++ b3_7
theorem group3_ok : (group3.map Prod.fst).all (fun d=>Frozen11RangeFilter.selected.has (KeyTree.key d))=true := by
  apply transfer
  simp only [group3,List.all_append,b3_0_ok,b3_1_ok,b3_2_ok,b3_3_ok,b3_4_ok,b3_5_ok,b3_6_ok,b3_7_ok,Bool.and_self]
end Frozen11RangeFast
