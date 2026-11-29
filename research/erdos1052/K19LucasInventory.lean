import K19LucasChunks
import K19EdgeCheck

/-! Reconstruct the certified-prime inventory and validate its use on the
ordinary-prime graph. Each row may reference earlier certificate indices. -/
namespace K19IndexedLucas

def seed : Array Nat := #[2]
def extend (v : Array Nat) (h : Nat × Nat) := (run h.1 h.2 v).1
def checkChunk (v : Array Nat) (h : Nat × Nat) := (run h.1 h.2 v).2
def chain : List (Nat × Nat) → Array Nat → Bool
  | [],_ => true
  | h::t,v => checkChunk v h && chain t (extend v h)

def inventory := chunks.foldl extend seed

end K19IndexedLucas
