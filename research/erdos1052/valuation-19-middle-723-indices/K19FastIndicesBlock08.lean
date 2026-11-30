import K19FastIndexLookup
namespace Frozen11RangeFast
open K19Middle
set_option maxRecDepth 65000
set_option maxHeartbeats 0
def b8_0 : List (Nat × Nat) := [(366829, 334211855881933), (367496, 562688791164865), (367674, 281572605901491), (368385, 562776254834770)]
theorem b8_0_ok : b8_0.all verifiedPair = true := by decide +kernel
#print axioms b8_0_ok
def b8_1 : List (Nat × Nat) := [(370163, 281475611481218), (371763, 562669840221794), (372288, 544592442625764), (372652, 562757300945987)]
theorem b8_1_ok : b8_1.all verifiedPair = true := by decide +kernel
#print axioms b8_1_ok
def b8_2 : List (Nat × Nat) := [(372830, 281606888577640), (375319, 281509882347879), (375363, 334189344243891), (376208, 281553639905896)]
theorem b8_2_ok : b8_2.all verifiedPair = true := by decide +kernel
#print axioms b8_2_ok
def b8_3 : List (Nat × Nat) := [(376919, 562738347695558), (377097, 281597404265535), (377444, 544658749098598), (380475, 281544157387166)]
theorem b8_3_ok : b8_3.all verifiedPair = true := by decide +kernel
#print axioms b8_3_ok
def b8_4 : List (Nat × Nat) := [(380519, 334230033234301), (380822, 544555760300667), (381186, 562719395083459), (381364, 281587920272854)]
theorem b8_4_ok : b8_4.all verifiedPair = true := by decide +kernel
#print axioms b8_4_ok
def b8_5 : List (Nat × Nat) := [(385631, 281578436599586), (385978, 544622062307270), (386342, 562787908590741), (386867, 544706717706540)]
theorem b8_5_ok : b8_5.all verifiedPair = true := by decide +kernel
#print axioms b8_5_ok
def b8_6 : List (Nat × Nat) := [(390787, 281612719985648), (394512, 544585377987069), (399668, 544651683599752), (400557, 544736343603320)]
theorem b8_6_ok : b8_6.all verifiedPair = true := by decide +kernel
#print axioms b8_6_ok
def b8_7 : List (Nat × Nat) := [(401810, 281496749583766), (406966, 281531023024082), (410344, 281477788697654), (411944, 562674192478168)]
theorem b8_7_ok : b8_7.all verifiedPair = true := by decide +kernel
#print axioms b8_7_ok
def group8 := b8_0 ++ b8_1 ++ b8_2 ++ b8_3 ++ b8_4 ++ b8_5 ++ b8_6 ++ b8_7
theorem group8_ok : (group8.map Prod.fst).all (fun d=>Frozen11RangeFilter.selected.has (KeyTree.key d))=true := by
  apply transfer
  simp only [group8,List.all_append,b8_0_ok,b8_1_ok,b8_2_ok,b8_3_ok,b8_4_ok,b8_5_ok,b8_6_ok,b8_7_ok,Bool.and_self]
end Frozen11RangeFast
