import Std

/-! A downward path forces each of its labels. Two forced distinct parents
of one ordinary child contradict uniqueness of parentage. -/
namespace K19ForkWitness

structure Witness where
  head : Nat
  left : Nat
  right : Nat
  common : Nat
  toLeft : List Nat
  toRight : List Nat

def follows (edges : Nat → List Nat) (p target : Nat) : List Nat → Bool
  | [] => p == target
  | q::tail => (edges p).contains q && follows edges q target tail

def valid (edges : Nat → List Nat) (w : Witness) : Bool :=
  decide (w.left ≠ w.right) && follows edges w.head w.left w.toLeft &&
  follows edges w.head w.right w.toRight && (edges w.left).contains w.common &&
  (edges w.right).contains w.common

theorem forced {edges : Nat → List Nat} {A : Nat → Prop}
    (down : ∀p,A p → ∀q∈edges p,A q) (path : List Nat) {p v : Nat}
    (start : A p) (ok : follows edges p v path=true) : A v := by
  induction path generalizing p with
  | nil =>
    have eq : p=v := by simpa [follows] using ok
    exact eq ▸ start
  | cons q tail ih =>
    have h : (edges p).contains q = true ∧ follows edges q v tail = true := by
      simpa only [follows,Bool.and_eq_true] using ok
    exact ih (down p start q (by simpa using h.1)) h.2

theorem impossible {edges : Nat → List Nat} {A : Nat → Prop}
    (down : ∀p,A p → ∀q∈edges p,A q)
    (unique : ∀p,A p → ∀r,A r → ∀q∈edges p,q∈edges r → p=r)
    {w : Witness} (ok : valid edges w=true) : ¬ A w.head := by
  intro hp
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨neq,left⟩,right⟩,a⟩,b⟩ := ok
  exact neq (unique _ (forced down _ hp left) _ (forced down _ hp right) _ a b)

#print axioms impossible
end K19ForkWitness
