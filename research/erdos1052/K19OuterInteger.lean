import Std

/-! Division-free certificates for an interval of possible supports. -/
namespace K19OuterInteger
structure Window where
  h : Nat
  lo : Nat
  hi : Nat
  scale : Nat
  capN : Nat
  capD : Nat
inductive Tree where
  | high | low
  | clash (child p v : Nat)
  | split (p : Nat) (absent present : Tree)
def check (w : Window) (k q : List Nat) : Tree → Bool
  | .high => decide (w.hi*k.prod ≤ (k.map (·+1)).prod*w.scale)
  | .low =>
    let roots := (q.filter (fun p=>k.all (fun v=>(v+1)%p != 0))).length
    decide ((q.map (·+1)).prod*w.scale*w.capN*(w.h+1)^roots ≤
      w.lo*q.prod*w.capD*(w.h-1)^roots)
  | .clash c p v =>
    k.contains c && k.contains p && k.contains v && p != v && (p+1)%c == 0 && (v+1)%c == 0
  | .split p l r => q.contains p && !k.contains p &&
    check w k (q.erase p) l && check w (p::k) q r
end K19OuterInteger
