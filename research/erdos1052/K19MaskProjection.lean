import JointListKernel
namespace K19MaskProjection
open JointListKernel

def dominates (bound : Nat) (reference : MaskMap) : MaskMap → Bool
  | .nil => true
  | .node l v m r =>
    let row := m % 2^bound
    (row &&& reference.get v == row) && dominates bound reference l && dominates bound reference r

theorem transfer {n : Nat} {a b : MaskMap} (ok : dominates n b a=true) {v i : Nat} (small : i<n)
    (hit : (a.get v).testBit i=true) : (b.get v).testBit i=true := by
  induction a with
  | nil => simp [MaskMap.get] at hit
  | node l w m r il ir =>
    simp only [dominates,Bool.and_eq_true,beq_iff_eq] at ok
    simp only [MaskMap.get] at hit
    by_cases less : v<w
    · exact il ok.1.2 (by simpa [less] using hit)
    by_cases eq : v=w
    · subst v
      have yes : m.testBit i=true := by simpa using hit
      have proj := congrArg (fun u : Nat=>u.testBit i) ok.1.1
      simpa [Nat.testBit_and,Nat.testBit_mod_two_pow,small,yes] using proj
    · exact ir ok.2 (by simpa [less,eq] using hit)

def trim (n : Nat) : MaskMap → MaskMap
  | .nil => .nil
  | .node l v m r => .node (trim n l) v (m%2^n) (trim n r)

theorem get_trim (n : Nat) (t : MaskMap) (v : Nat) : (trim n t).get v=t.get v%2^n := by
  induction t with
  | nil => simp [trim,MaskMap.get]
  | node l w m r il ir =>
    simp only [trim,MaskMap.get]
    split <;> first | assumption | split <;> simp_all

theorem hit_trim (n : Nat) (t : MaskMap) {v i : Nat} (small : i<n) (hit : (t.get v).testBit i=true) :
    ((trim n t).get v).testBit i=true := by
  simp [get_trim,Nat.testBit_mod_two_pow,small,hit]

#print axioms transfer
end K19MaskProjection
