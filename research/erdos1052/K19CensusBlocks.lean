import K19LeanCensus
namespace K19LeanCensus

/-- Test families that use at least one element of a short front. -/
def block (r : Data) (rest : List Nat) : List Nat → Nat → Nat → Bool
  | [],_,_ => true
  | p::ps,c,d => if c<p then eligible r d else
    block r rest ps c d && families r (ps++rest) (c/p) (d*p)

theorem prepend {r : Data} {rest : List Nat} (front : List Nat) {c d : Nat}
    (tests : block r rest front c d=true) (next : families r rest c d=true) :
    families r (front++rest) c d=true := by
  induction front with
  | nil => exact next
  | cons p ps ih =>
    by_cases small : c<p
    · simpa only [block,families,List.cons_append,if_pos small] using tests
    · simp only [block,if_neg small,Bool.and_eq_true] at tests
      simp only [List.cons_append,families,if_neg small,Bool.and_eq_true]
      exact ⟨ih tests.1,tests.2⟩

#print axioms prepend
end K19LeanCensus
