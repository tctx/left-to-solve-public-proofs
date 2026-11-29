import K19DirectRemaining
namespace K19Middle.DirectRemaining
structure Tally where
  mid : Nat
  fine : List Nat
deriving DecidableEq

def merge (a b : Tally) : Tally := ⟨a.mid+b.mid,a.fine++b.fine⟩
def classify (d : Nat) : Tally :=
  let k:=KeyTree.key d
  if LiteralKeys.keys11.has k then ⟨0,[]⟩
  else if LiteralKeys.keys13.has k then ⟨1,[]⟩ else ⟨1,[d]⟩
def tally : List Nat→Tally
  | [] => ⟨0,[]⟩
  | d::ds => merge (classify d) (tally ds)

theorem append (p q : List Nat) : tally (p++q)=merge (tally p) (tally q) := by
  induction p with
  | nil => simp [tally,merge]
  | cons x xs ih => simp only [List.cons_append,tally,ih,merge,Nat.add_assoc,List.append_assoc]
end K19Middle.DirectRemaining
