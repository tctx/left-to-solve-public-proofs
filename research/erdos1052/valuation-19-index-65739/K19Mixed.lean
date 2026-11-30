import JointListKernel
namespace K19Mixed
open JointListKernel
def availableRoot (K : List Nat) (q : Nat) : Bool := K.all fun p => decide (¬q ∣ p+1)

def rootLowHit (I : Input) (h : Nat) (K : List Nat) (U : List Label) : Bool :=
  let Q := U.map Label.value
  let pair := productPair Q
  let c := (Q.filter (availableRoot K)).length
  decide (pair.1*(I.cutoff+1)^c*I.capN*windowscale ≤ h*pair.2*(I.cutoff-1)^c*I.capD)

def rootVerify (I : Input) (x : State) : Trace → Bool
  | .collision s => (x.must s).any fun p => !(x.may s).any fun v=>v.value==p
  | .tooLarge s => highHit (I.high s) (x.must s)
  | .tooSmall s =>
    decide (upperN I.cutoff (bump scale I.capN I.capD) (x.may s)*windowscale ≤ I.low s*scale) ||
      rootLowHit I (I.low s) (x.must s) (x.may s)
  | .excludeOne s v k => highHit (I.high s) ((x.must s).insert v) && rootVerify I (ban I x s v) k
  | .split v a b c =>
    rootVerify I (absent I x v) a && rootVerify I (choose I x false v) b && rootVerify I (choose I x true v) c

def rootCover (I : Input) (x : State) (groups : List (List Nat)) : Cover → Bool
  | .close k => rootVerify I x k
  | .next l r =>
    match groups with
    | []=>false
    | g::gs=>rootCover I (cluster I false x g) gs l && rootCover I (cluster I true x g) gs r

end K19Mixed
