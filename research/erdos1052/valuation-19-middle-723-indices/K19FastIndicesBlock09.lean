import K19FastIndexLookup
namespace Frozen11RangeFast
open K19Middle
set_option maxRecDepth 65000
set_option maxHeartbeats 0
def b9_0 : List (Nat × Nat) := [(412833, 562761653878871), (414247, 544765971111415), (415500, 281512059829401), (415544, 334191929201533)]
theorem b9_0_ok : b9_0.all verifiedPair = true := by decide +kernel
#print axioms b9_0_ok
def b9_1 : List (Nat × Nat) := [(416211, 562655242026770), (416389, 281555817725882), (417100, 562742700481838), (420656, 281546335133805)]
theorem b9_1_ok : b9_1.all verifiedPair = true := by decide +kernel
#print axioms b9_1_ok
def b9_2 : List (Nat × Nat) := [(420700, 334232618506673), (421367, 562723747723141), (421545, 281590098357999), (424034, 281493097912031)]
theorem b9_2_ok : b9_2.all verifiedPair = true := by decide +kernel
#print axioms b9_2_ok
def b9_3 : List (Nat × Nat) := [(425812, 281580614611376), (429190, 281527370907740), (429234, 334210105470115), (429537, 544523292306477)]
theorem b9_3_ok : b9_3.all verifiedPair = true := by decide +kernel
#print axioms b9_3_ok
def b9_4 : List (Nat × Nat) := [(429901, 562685844120670), (430790, 562773307332490), (430968, 281614898262620), (434346, 281561648076335)]
theorem b9_4_ok : b9_4.all verifiedPair = true := by decide +kernel
#print axioms b9_4_ok
def b9_5 : List (Nat × Nat) := [(434390, 334250796988294), (434693, 544589590359961), (435057, 562754353542977), (435235, 281605413680754)]
theorem b9_5_ok : b9_5.all verifiedPair = true := by decide +kernel
#print axioms b9_5_ok
def b9_6 : List (Nat × Nat) := [(437768, 334187593949977), (438613, 281552165287896), (439502, 281595929418322), (439849, 544655896485519)]
theorem b9_6_ok : b9_6.all verifiedPair = true := by decide +kernel
#print axioms b9_6_ok
def b9_7 : List (Nat × Nat) := [(440738, 544740557143933), (442924, 334228282727281), (443227, 544552908226986), (443769, 281586445475312)]
theorem b9_7_ok : b9_7.all verifiedPair = true := by decide +kernel
#print axioms b9_7_ok
def group9 := b9_0 ++ b9_1 ++ b9_2 ++ b9_3 ++ b9_4 ++ b9_5 ++ b9_6 ++ b9_7
theorem group9_ok : (group9.map Prod.fst).all (fun d=>Frozen11RangeFilter.selected.has (KeyTree.key d))=true := by
  apply transfer
  simp only [group9,List.all_append,b9_0_ok,b9_1_ok,b9_2_ok,b9_3_ok,b9_4_ok,b9_5_ok,b9_6_ok,b9_7_ok,Bool.and_self]
end Frozen11RangeFast
