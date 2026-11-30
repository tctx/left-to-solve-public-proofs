import K19FastIndexLookup
namespace Frozen11RangeFast
open K19Middle
set_option maxRecDepth 65000
set_option maxHeartbeats 0
def b4_0 : List (Nat × Nat) := [(171036, 281552233530004), (172272, 544656028498238), (173161, 544740689177172), (175650, 544553040214742)]
theorem b4_0_ok : b4_0.all verifiedPair = true := by decide +kernel
#print axioms b4_0_ok
def b4_1 : List (Nat × Nat) := [(181348, 281620798095216), (181695, 544703996866574), (188104, 281514305560681), (189340, 544582657753202)]
theorem b4_1_ok : b4_1.all verifiedPair = true := by decide +kernel
#print axioms b4_1_ok
def b4_2 : List (Nat × Nat) := [(195385, 544733622615372), (196638, 281495343492044), (196682, 334172084705231), (200541, 544799946277476)]
theorem b4_2_ok : b4_2.all verifiedPair = true := by decide +kernel
#print axioms b4_2_ok
def b4_3 : List (Nat × Nat) := [(201794, 281529616761163), (201838, 334212771594218), (202505, 562690332884675), (202683, 281573377386673)]
theorem b4_3_ok : b4_3.all verifiedPair = true := by decide +kernel
#print axioms b4_3_ok
def b4_4 : List (Nat × Nat) := [(205172, 281476382700643), (206772, 562671381889680), (206950, 281563894203199), (207661, 562758842853508)]
theorem b4_4_ok : b4_4.all verifiedPair = true := by decide +kernel
#print axioms b4_4_ok
def b4_5 : List (Nat × Nat) := [(207839, 281607660156754), (210328, 281510653661204), (210372, 334190259894496), (211217, 281554411339112)]
theorem b4_5_ok : b4_5.all verifiedPair = true := by decide +kernel
#print axioms b4_5_ok
def b4_6 : List (Nat × Nat) := [(211928, 562739889551148), (215484, 281544928794401), (216373, 281588691799995), (220640, 281579208100744)]
theorem b4_6_ok : b4_6.all verifiedPair = true := by decide +kernel
#print axioms b4_6_ok
def b4_7 : List (Nat × Nat) := [(220987, 544623554525767), (221351, 562789450582123), (221529, 281622976434672), (224062, 334208436072286)]
theorem b4_7_ok : b4_7.all verifiedPair = true := by decide +kernel
#print axioms b4_7_ok
def group4 := b4_0 ++ b4_1 ++ b4_2 ++ b4_3 ++ b4_4 ++ b4_5 ++ b4_6 ++ b4_7
theorem group4_ok : (group4.map Prod.fst).all (fun d=>Frozen11RangeFilter.selected.has (KeyTree.key d))=true := by
  apply transfer
  simp only [group4,List.all_append,b4_0_ok,b4_1_ok,b4_2_ok,b4_3_ok,b4_4_ok,b4_5_ok,b4_6_ok,b4_7_ok,Bool.and_self]
end Frozen11RangeFast
