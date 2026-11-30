import K19WideAnchor

namespace K19NatAnchors

def Claim (a b : Nat) : Prop :=
  2^a ≤ (257:Nat)^b ∧ 75557863725914323419136*257^b ≤ 75557863725914323419137*2^a

theorem wide : Claim 2339567354491264741570633 292240454210014903803228 := K19WideAnchor.anchor

#print axioms wide
end K19NatAnchors
