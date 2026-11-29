import K19StructuralGraph
import K19PrimeLookup

/-! Certify the arithmetic on all child edges with the same Lucas-prime
pool. Bounded lookup supplies membership for each prime the checker uses. -/
namespace K19EdgeCheck
open K19ComputedMasks K19AllMaskTransfer K19ForwardMasks

def good (cert : Array Nat) (r : Row) (i : Nat) : Bool :=
  let q := name i
  K19PrimeLookup.has cert q && decide (q≠2 ∧ q≠257 ∧ q≤r.value ∧ q∣r.value+1)

def check (cert : Array Nat) : Bool :=
  rows.all (fun r=>r.kids.all (good cert r))

theorem edges {cert : Array Nat} {Prime : Nat → Prop} (known : ∀p∈cert,Prime p)
    (pass : check cert=true) :
    ∀r∈rows,∀i∈r.kids,Prime (name i) ∧ name i≠2 ∧ name i≠257 ∧
      name i≤r.value ∧ name i∣r.value+1 := by
  intro r hr i hi
  have valid := List.all_eq_true.mp (List.all_eq_true.mp pass r hr) i hi
  change (_ && decide _) = true at valid
  obtain ⟨hit,rest⟩ := Bool.and_eq_true_iff.mp valid
  exact ⟨K19PrimeLookup.sound known hit,of_decide_eq_true rest⟩

#print axioms edges
end K19EdgeCheck
