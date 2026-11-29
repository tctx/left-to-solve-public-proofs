import K19MandatoryLookup
import K19MiddleKernel

/-! Reconstruct interval endpoints from short indices in the existing
mandatory-candidate mantissa table. -/
namespace K19Middle.KeyTree
def key (d : Nat) := (K19Mandatory.atIndex d).lo / 65536

def nth (wire : Array Nat) (i : Nat) : Nat :=
  ((wire[i/8]?.getD 0) >>> (20*(i%8))) % 1048576

def build (wire : Array Nat) : Nat → Nat → Nat → Keys
  | 0,start,_ => .leaf (key (nth wire (2*start))) (key (nth wire (2*start+1)))
  | fuel+1,start,n =>
    if n≤1 then .leaf (key (nth wire (2*start))) (key (nth wire (2*start+1)))
    else
      let l := build wire fuel start (n/2)
      let r := build wire fuel (start+n/2) (n-n/2)
      .node l.lo r.hi l r
end K19Middle.KeyTree
