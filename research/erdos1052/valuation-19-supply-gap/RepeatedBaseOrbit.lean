import K18SupplyBand

namespace RepeatedBaseOrbit
def residue (p : Nat) : Nat → Nat
  | 0 => 257%p
  | k+1 => (residue p k)^2%p

def avoids (p b : Nat) : Nat → Bool
  | 0 => true
  | t+1 => (b+1)%p != 0 && avoids p (b^2%p) t

def check (u : Nat) : Bool :=
  let p := 2*u-1
  u==1 || avoids p (residue p 8) 36

set_option maxRecDepth 100000 in
theorem checked : K18SupplyBand.allowed.all check=true := by decide +kernel
#print axioms checked
end RepeatedBaseOrbit
