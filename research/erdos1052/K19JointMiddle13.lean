import K19MiddleKeyTree
import K19JointRequests
import K19MiddleShape13
namespace K19Middle.Joint13
open K19Middle JointListKernel K19JointRequests
def pool := K19ComputedMasks.labels.filter (fun l => decide (l.value≤10^13))
def I (k : Nat) : Input := ⟨pool,aboveMap,clashMap,10000000000000,9999999999999,9999999999970,(fun s=>low s k),(fun s=>high s k)⟩
private def keyRanges : Array Nat := #[0x2b0402b04040b8040b804fbcc4fbcc7e7c67e7c6,0x492444924445cca45cca7029f7029f0c8b60c8b6,0x65bf165bf1626776267708084080843d3f93d3f9,0x731f4731f400bd700bd73b61c3b61c152f3152f3,0x749917499136659366591d59f1d59f1a0251a025,0x602756027543c4143c410e5530e5533345833458,0x3324b3324b1a1911a19158150581506dc906dc90,0x584c9584c96788e6788e4e7d44e7d414ac114ac1,0x27779277790e6bf0e6bf1a50a1a50a4910449104,0x4bf344bf340cb510cb5128b9d28b9d2acf32acf3,0x24a3024a36be5b6be5b2a5a92a5a90df750df75,0x38c7038c744e0044e003b10b3b10b0034d0034d,0xd0360d036640af640af6515a6515a0ccbd0ccbd,0x43edc43edc1d81f1d81f5ed585ed584c4194c419,0x5256f5256f2c2462c2467cb447cb4434b1734b17,0x6ef1c6ef1c7e2e17e2e1362b4362b463e0363e03,0x73ced73ced630d1630d15fb575fb572d9e32d9e3,0x54baa54baa1f4bc1f4bc34c8334c834a7c34a7c3,0x7aed37aed33642036420]
def keys : Keys := KeyTree.build keyRanges 7 0 74
def groups : List (List Nat) := [[3,5,19],[7,223,1783],[31,991],[4111]]
def pass := Shape.coverPass (I 0) keys Shape13.program groups 0 (Shape.initial (I 0))
end K19Middle.Joint13
