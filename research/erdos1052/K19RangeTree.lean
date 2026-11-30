import K19OuterInteger
namespace K19RangeTree
open K19OuterInteger
/-! A missing child records the primality obligation separately. -/
inductive Trace where
  | ordinary (t : Tree)
  | missing (child parent : Nat)
  | split (p : Nat) (absent present : Trace)
def check (candidate : Nat) (w : Window) (k q : List Nat) : Trace → Bool
  | .ordinary t => K19OuterInteger.check w k q t
  | .missing c p => c == candidate && c != 2 && c != 257 && decide (c≤w.h) &&
      k.contains p && !q.contains c && (p+1)%c == 0
  | .split p l r => q.contains p && !k.contains p &&
      check candidate w k (q.erase p) l && check candidate w (p::k) q r
end K19RangeTree
