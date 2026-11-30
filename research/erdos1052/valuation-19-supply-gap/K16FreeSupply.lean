import K18SupplyBand

namespace K16FreeSupply
def test (u : Nat) := u%65536 != 1 || u==1 ||
  [5,19,53,89,113].any (fun v=>(2*u-1)%v==0)
set_option maxRecDepth 100000 in
theorem checked : K18SupplyBand.allowed.all test=true := by decide +kernel
#print axioms checked
end K16FreeSupply
