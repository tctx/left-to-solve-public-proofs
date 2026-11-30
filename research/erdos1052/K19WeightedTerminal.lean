import K19Mixed

/-! Positive-denominator integer test for the Euler product of possible
labels and the total remaining allowance for the large-root weights. -/
namespace K19WeightedTerminal
open JointListKernel

def available (K : List Nat) (U : List Label) : List Nat :=
  (U.map Label.value).filter (K19Mixed.availableRoot K)

def hit (weight : Nat → Nat) (I : Input) (h : Nat) (K : List Nat) (U : List Label) : Bool :=
  let pair := productPair (U.map Label.value)
  let units := ((available K U).map weight).sum
  decide (units<scale ∧ pair.1*I.capN*scale*windowscale≤h*pair.2*I.capD*(scale-units))

theorem positive_budget {weight I h K U} (ok : hit weight I h K U=true) :
    ((available K U).map weight).sum < scale := (of_decide_eq_true ok).1

#print axioms positive_budget
def rootVerify (weight : Nat → Nat) (I : Input) (x : State) : Trace → Bool
  | .collision s => (x.must s).any fun p => !(x.may s).any fun v=>v.value==p
  | .tooLarge s => highHit (I.high s) (x.must s)
  | .tooSmall s =>
    decide (upperN I.cutoff (bump scale I.capN I.capD) (x.may s)*windowscale ≤ I.low s*scale) ||
      hit weight I (I.low s) (x.must s) (x.may s)
  | .excludeOne s v k => highHit (I.high s) ((x.must s).insert v) && rootVerify weight I (ban I x s v) k
  | .split v a b c =>
    rootVerify weight I (absent I x v) a && rootVerify weight I (choose I x false v) b && rootVerify weight I (choose I x true v) c

def rootCover (weight : Nat → Nat) (I : Input) (x : State) (groups : List (List Nat)) : Cover → Bool
  | .close k => rootVerify weight I x k
  | .next l r =>
    match groups with
    | []=>false
    | g::gs=>rootCover weight I (cluster I false x g) gs l && rootCover weight I (cluster I true x g) gs r


end K19WeightedTerminal
