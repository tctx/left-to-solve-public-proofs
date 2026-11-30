import K19FastIndexLookup
namespace Frozen11RangeFast
open K19Middle
set_option maxRecDepth 65000
set_option maxHeartbeats 0
def b10_0 : List (Nat × Nat) := [(445894, 544806881650346), (448383, 544619209886336), (448925, 281620729836489), (449272, 544703864842229)]
theorem b10_0_ok : b10_0.all verifiedPair = true := by decide +kernel
#print axioms b10_0_ok
def b10_1 : List (Nat × Nat) := [(455681, 281514237327765), (456917, 544582525758267), (462962, 544733490583846), (464215, 281495275263725)]
theorem b10_1_ok : b10_1.all verifiedPair = true := by decide +kernel
#print axioms b10_1_ok
def b10_2 : List (Nat × Nat) := [(464259, 334172003709220), (468118, 544799814229875), (469371, 281529548524536), (469415, 334212690588346)]
theorem b10_2_ok : b10_2.all verifiedPair = true := by decide +kernel
#print axioms b10_2_ok
def b10_3 : List (Nat × Nat) := [(470082, 562690196500835), (470260, 281573309139440), (470971, 562777660389183), (475238, 562758706453063)]
theorem b10_3_ok : b10_3.all verifiedPair = true := by decide +kernel
#print axioms b10_3_ok
def b10_4 : List (Nat × Nat) := [(475416, 281607591901211), (477905, 281510585429173), (477949, 334190178894080), (478794, 281554343096476)]
theorem b10_4_ok : b10_4.all verifiedPair = true := by decide +kernel
#print axioms b10_4_ok
def b10_5 : List (Nat × Nat) := [(479505, 562739753155297), (479683, 281598107565418), (483061, 281544860554063), (483105, 334230867986113)]
theorem b10_5_ok : b10_5.all verifiedPair = true := by decide +kernel
#print axioms b10_5_ok
def b10_6 : List (Nat × Nat) := [(483408, 544557120348725), (483772, 562720800495864), (483950, 281588623549050), (488217, 281579139852097)]
theorem b10_6_ok : b10_6.all verifiedPair = true := by decide +kernel
#print axioms b10_6_ok
def b10_7 : List (Nat × Nat) := [(488564, 544623422520919), (489106, 281622908175417), (489453, 544708078131619), (491639, 334208355067465)]
theorem b10_7_ok : b10_7.all verifiedPair = true := by decide +kernel
#print axioms b10_7_ok
def group10 := b10_0 ++ b10_1 ++ b10_2 ++ b10_3 ++ b10_4 ++ b10_5 ++ b10_6 ++ b10_7
theorem group10_ok : (group10.map Prod.fst).all (fun d=>Frozen11RangeFilter.selected.has (KeyTree.key d))=true := by
  apply transfer
  simp only [group10,List.all_append,b10_0_ok,b10_1_ok,b10_2_ok,b10_3_ok,b10_4_ok,b10_5_ok,b10_6_ok,b10_7_ok,Bool.and_self]
end Frozen11RangeFast
