import K19FastIndexLookup
namespace Frozen11RangeFast
open K19Middle
set_option maxRecDepth 65000
set_option maxHeartbeats 0
def b0_0 : List (Nat × Nat) := [(1600, 562668571315230), (2125, 544591214486497), (2489, 562756031842186), (2667, 281606253511028)]
theorem b0_0_ok : b0_0.all verifiedPair = true := by decide +kernel
#print axioms b0_0_ok
def b0_1 : List (Nat × Nat) := [(5200, 334188590595797), (6045, 281553004959367), (6934, 281596769220311), (7281, 544657520809799)]
theorem b0_1_ok : b0_1.all verifiedPair = true := by decide +kernel
#print axioms b0_1_ok
def b0_2 : List (Nat × Nat) := [(10312, 281543522462022), (10356, 334229279494447), (10659, 544554532244125), (11023, 562718126065142)]
theorem b0_2_ok : b0_2.all verifiedPair = true := by decide +kernel
#print axioms b0_2_ok
def b0_3 : List (Nat × Nat) := [(11201, 281587285249018), (15468, 281577801597138), (15815, 544620834101206), (16179, 562786639417914)]
theorem b0_3_ok : b0_3.all verifiedPair = true := by decide +kernel
#print axioms b0_3_ok
def b0_4 : List (Nat × Nat) := [(16357, 281621569712441), (16704, 544705489309565), (20624, 281612084905885), (21860, 544771809546319)]
theorem b0_4_ok : b0_4.all verifiedPair = true := by decide +kernel
#print axioms b0_4_ok
def b0_5 : List (Nat × Nat) := [(24349, 544584149863734), (29505, 544650455326888), (30394, 544735115139534), (31647, 281496114765534)]
theorem b0_5_ok : b0_5.all verifiedPair = true := by decide +kernel
#print axioms b0_5_ok
def b0_6 : List (Nat × Nat) := [(31691, 334173000308546), (35550, 544801438983360), (36803, 281530388128558), (36847, 334213687309012)]
theorem b0_6_ok : b0_6.all verifiedPair = true := by decide +kernel
#print axioms b0_6_ok
def b0_7 : List (Nat × Nat) := [(37514, 562691874608708), (38928, 544698423204389), (40181, 281477153922182), (41781, 562672923561789)]
theorem b0_7_ok : b0_7.all verifiedPair = true := by decide +kernel
#print axioms b0_7_ok
def group0 := b0_0 ++ b0_1 ++ b0_2 ++ b0_3 ++ b0_4 ++ b0_5 ++ b0_6 ++ b0_7
theorem group0_ok : (group0.map Prod.fst).all (fun d=>Frozen11RangeFilter.selected.has (KeyTree.key d))=true := by
  apply transfer
  simp only [group0,List.all_append,b0_0_ok,b0_1_ok,b0_2_ok,b0_3_ok,b0_4_ok,b0_5_ok,b0_6_ok,b0_7_ok,Bool.and_self]
end Frozen11RangeFast
