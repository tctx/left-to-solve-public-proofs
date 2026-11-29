import Std

/-! A bounded lookup in a sorted prime-certificate array. Soundness only
uses membership, so a missing key or a malformed ordering cannot introduce
an uncertified value. -/
namespace K19PrimeLookup

def seek (pool : Array Nat) (key : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | fuel+1,lo,hi =>
    if lo≥hi then false else
    let i := (lo+hi)/2
    match pool[i]? with
    | none => false
    | some p =>
      if p=key then true
      else if key<p then seek pool key fuel lo i
      else seek pool key fuel (i+1) hi

theorem mem_of_seek (pool : Array Nat) (key fuel lo hi : Nat)
    (hit : seek pool key fuel lo hi=true) : key∈pool := by
  induction fuel generalizing lo hi with
  | zero => simp [seek] at hit
  | succ fuel ih =>
    simp only [seek] at hit
    split at hit
    next => contradiction
    next =>
      split at hit
      next => contradiction
      next p read =>
        split at hit
        next eq =>
          subst key
          apply Array.mem_iff_getElem.mpr
          obtain ⟨bound, val⟩ := getElem?_eq_some_iff.mp read
          exact ⟨_,bound,val⟩
        next =>
          split at hit <;> exact ih _ _ hit

def has (pool : Array Nat) (key : Nat) : Bool :=
  seek pool key (pool.size.log2+2) 0 pool.size

theorem sound {pool : Array Nat} {key : Nat} {P : Nat → Prop}
    (known : ∀p∈pool,P p) (hit : has pool key=true) : P key :=
  known key (mem_of_seek pool key _ _ _ hit)

#print axioms sound
end K19PrimeLookup
