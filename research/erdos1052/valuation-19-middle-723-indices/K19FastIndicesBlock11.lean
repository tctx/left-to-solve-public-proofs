import K19FastIndexLookup
namespace Frozen11RangeFast
open K19Middle
set_option maxRecDepth 65000
set_option maxHeartbeats 0
def b11_0 : List (Nat × Nat) := [(492306, 562682897091911), (493373, 281613423323783), (494609, 544774398683573), (497098, 544586738109098)]
theorem b11_0_ok : b11_0.all verifiedPair = true := by decide +kernel
#print axioms b11_0_ok
def b11_1 : List (Nat × Nat) := [(497640, 281603938791592), (497987, 544671388017616), (502254, 544653043887382), (503143, 544737704102391)]
theorem b11_1_ok : b11_1.all verifiedPair = true := by decide +kernel
#print axioms b11_1_ok
def b11_2 : List (Nat × Nat) := [(508299, 544804028261434), (509552, 281531726158176), (511677, 544701011992860), (512930, 281478491698793)]
theorem b11_2_ok : b11_2.all verifiedPair = true := by decide +kernel
#print axioms b11_2_ok
def b11_3 : List (Nat × Nat) := [(514530, 562675597777677), (518797, 562656647278950), (518975, 281556520921902), (519686, 562744105952448)]
theorem b11_3_ok : b11_3.all verifiedPair = true := by decide +kernel
#print axioms b11_3_ok
def b11_4 : List (Nat × Nat) := [(523242, 281547038306142), (523286, 334233453264942), (523953, 562725153146416), (524131, 281590801639636)]
theorem b11_4_ok : b11_4.all verifiedPair = true := by decide +kernel
#print axioms b11_4_ok
def group11 := b11_0 ++ b11_1 ++ b11_2 ++ b11_3 ++ b11_4
theorem group11_ok : (group11.map Prod.fst).all (fun d=>Frozen11RangeFilter.selected.has (KeyTree.key d))=true := by
  apply transfer
  simp only [group11,List.all_append,b11_0_ok,b11_1_ok,b11_2_ok,b11_3_ok,b11_4_ok,Bool.and_self]
end Frozen11RangeFast
