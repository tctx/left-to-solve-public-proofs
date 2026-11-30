import K19FastIndexLookup
namespace Frozen11RangeFast
open K19Middle
set_option maxRecDepth 65000
set_option maxHeartbeats 0
def b5_0 : List (Nat × Nat) := [(224729, 562683033473981), (224907, 281569724720896), (225796, 281613491580739), (227032, 544774530725014)]
theorem b5_0_ok : b5_0.all verifiedPair = true := by decide +kernel
#print axioms b5_0_ok
def b5_1 : List (Nat × Nat) := [(229521, 544586870105054), (230063, 281604007046249), (230410, 544671520034090), (234677, 544653175899409)]
theorem b5_1_ok : b5_1.all verifiedPair = true := by decide +kernel
#print axioms b5_1_ok
def b5_2 : List (Nat × Nat) := [(238055, 544550188155307), (240722, 544804160310057), (243211, 544616489483477), (244100, 544701144016514)]
theorem b5_2_ok : b5_2.all verifiedPair = true := by decide +kernel
#print axioms b5_2_ok
def b5_3 : List (Nat × Nat) := [(245353, 281478559923045), (246953, 562675734157979), (249256, 544767463724209), (250509, 281512831148691)]
theorem b5_3_ok : b5_3.all verifiedPair = true := by decide +kernel
#print axioms b5_3_ok
def b5_4 : List (Nat × Nat) := [(250553, 334192844859221), (251220, 562656783654658), (251398, 281556589165066), (252109, 562744242349354)]
theorem b5_4_ok : b5_4.all verifiedPair = true := by decide +kernel
#print axioms b5_4_ok
def b5_5 : List (Nat × Nat) := [(255665, 281547106547007), (255709, 334233534275846), (256376, 562725289538728), (256554, 281590869891109)]
theorem b5_5_ok : b5_5.all verifiedPair = true := by decide +kernel
#print axioms b5_5_ok
def b5_6 : List (Nat × Nat) := [(259043, 281493869179368), (259087, 334170334501712), (260643, 562706337366419), (260821, 281581386118501)]
theorem b5_6_ok : b5_6.all verifiedPair = true := by decide +kernel
#print axioms b5_6_ok
def b5_7 : List (Nat × Nat) := [(264199, 281528142268982), (264243, 334211021177604), (264546, 544524784254352), (265977, 281615669863679)]
theorem b5_7_ok : b5_7.all verifiedPair = true := by decide +kernel
#print axioms b5_7_ok
def group5 := b5_0 ++ b5_1 ++ b5_2 ++ b5_3 ++ b5_4 ++ b5_5 ++ b5_6 ++ b5_7
theorem group5_ok : (group5.map Prod.fst).all (fun d=>Frozen11RangeFilter.selected.has (KeyTree.key d))=true := by
  apply transfer
  simp only [group5,List.all_append,b5_0_ok,b5_1_ok,b5_2_ok,b5_3_ok,b5_4_ok,b5_5_ok,b5_6_ok,b5_7_ok,Bool.and_self]
end Frozen11RangeFast
