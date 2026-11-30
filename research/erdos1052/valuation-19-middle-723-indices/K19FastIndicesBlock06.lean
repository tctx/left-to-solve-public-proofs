import K19FastIndexLookup
namespace Frozen11RangeFast
open K19Middle
set_option maxRecDepth 65000
set_option maxHeartbeats 0
def b6_0 : List (Nat × Nat) := [(269355, 281562419531493), (269702, 544591082489488), (270066, 562755895442422), (272777, 334188509595786)]
theorem b6_0_ok : b6_0.all verifiedPair = true := by decide +kernel
#print axioms b6_0_ok
def b6_1 : List (Nat × Nat) := [(274511, 281596700967408), (274858, 544657388796719), (277889, 281543454222025), (277933, 334229198484574)]
theorem b6_1_ok : b6_1.all verifiedPair = true := by decide +kernel
#print axioms b6_1_ok
def b6_2 : List (Nat × Nat) := [(278600, 562717989674565), (278778, 281587216998413), (283045, 281577733348832), (283392, 544620702097018)]
theorem b6_2_ok : b6_2.all verifiedPair = true := by decide +kernel
#print axioms b6_2_ok
def b6_3 : List (Nat × Nat) := [(283756, 562786503010732), (283934, 281621501453527), (284281, 544705357284858), (289437, 544771677505537)]
theorem b6_3_ok : b6_3.all verifiedPair = true := by decide +kernel
#print axioms b6_3_ok
def b6_4 : List (Nat × Nat) := [(291926, 544584017868437), (297082, 544650323315520), (297971, 544734983107647), (299224, 281496046537027)]
theorem b6_4_ok : b6_4.all verifiedPair = true := by decide +kernel
#print axioms b6_4_ok
def b6_5 : List (Nat × Nat) := [(303127, 544801306935397), (304380, 281530319891744), (304424, 334213606302918), (306505, 544698291181395)]
theorem b6_5_ok : b6_5.all verifiedPair = true := by decide +kernel
#print axioms b6_5_ok
def b6_6 : List (Nat × Nat) := [(307758, 281477085698271), (309358, 562672787182169), (310247, 562760248364434), (310425, 281608363482252)]
theorem b6_6_ok : b6_6.all verifiedPair = true := by decide +kernel
#print axioms b6_6_ok
def b6_7 : List (Nat × Nat) := [(312914, 281511356744424), (312958, 334191094546972), (313625, 562653836778101), (314514, 562741295014738)]
theorem b6_7_ok : b6_7.all verifiedPair = true := by decide +kernel
#print axioms b6_7_ok
def group6 := b6_0 ++ b6_1 ++ b6_2 ++ b6_3 ++ b6_4 ++ b6_5 ++ b6_6 ++ b6_7
theorem group6_ok : (group6.map Prod.fst).all (fun d=>Frozen11RangeFilter.selected.has (KeyTree.key d))=true := by
  apply transfer
  simp only [group6,List.all_append,b6_0_ok,b6_1_ok,b6_2_ok,b6_3_ok,b6_4_ok,b6_5_ok,b6_6_ok,b6_7_ok,Bool.and_self]
end Frozen11RangeFast
