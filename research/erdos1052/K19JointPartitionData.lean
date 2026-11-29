import K19JointMiddle8
import K19JointMiddle11
import K19JointMiddle13
import K19FineNumbers

/-! Every mandatory index lies in one of the three excluded middle ranges
or in the fine terminal registry. -/
namespace K19Middle.JointPartition
open K19FineTransport

def listed (d : Nat) :=
  let k := KeyTree.key d
  Joint8.keys.has k || Joint11.keys.has k || Joint13.keys.has k || boxes.any (fun z=>z.1==d)

end K19Middle.JointPartition
