import Std
namespace K19RangeRows
structure Row where
  side : Bool
  core : List Nat
  possible : List Nat

def fetch : List Row → Bool → Nat → Option (List Nat × List Nat)
  | [],_,_ => none
  | r::_,s,0 => if r.side=s then some (r.core,r.possible) else none
  | _::rs,s,i+1 => fetch rs s i

theorem found (rs : List Row) {s i pair} (h : fetch rs s i=some pair) :
    (⟨s,pair.1,pair.2⟩ : Row) ∈ rs := by
  induction rs generalizing i with
  | nil => cases h
  | cons r rs ih =>
    cases i with
    | zero =>
      cases r with
      | mk t a b =>
        by_cases hs : t=s
        · subst t
          have eq : (a,b)=pair := by simpa [fetch] using h
          subst pair
          exact List.mem_cons_self
        · simp [fetch,hs] at h
    | succ i => exact List.mem_cons_of_mem _ (ih h)
#print axioms found
end K19RangeRows
