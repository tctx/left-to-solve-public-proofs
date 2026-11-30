import MixedSevenExact

namespace MixedSevenFourToggle

open MixedSevenExact
open MixedCyclotomicSignature (Chain)

/-- Each bit selects one fresh prime, of class 2, 3, 4, 5 modulo 7 respectively. -/
def toggle (s : State) (mask : Fin 16) : State :=
  let x := if mask.val.testBit 0 then step s 2 else s
  let y := if mask.val.testBit 1 then step x 3 else x
  let z := if mask.val.testBit 2 then step y 4 else y
  if mask.val.testBit 3 then step z 5 else z

def exception (s : State) (a : Fin 7) : Bool :=
  (3*s.m+s.n==4) && (a*s.u==exceptionalAt s.m)

def count (m n : Fin 6) (v : Fin 7) : Nat :=
  ((List.finRange 16).filter (fun mask=>exception (toggle ⟨m,n,1,false⟩ mask) v)).length

set_option maxHeartbeats 3000000 in
theorem at_most_two : ∀m n : Fin 6,∀v : Fin 7,count m n v≤2 := by decide +kernel

/-- The table bound applies with arbitrary incoming rotation and inversion. -/
theorem all_states (s : State) (a : Fin 7) :
    ((List.finRange 16).filter (fun mask=>exception (toggle s mask) a)).length≤2 := by
  have same (mask : Fin 16) : exception (toggle s mask) a =
      exception (toggle ⟨s.m,s.n,1,false⟩ mask) (a*s.u) := by
    simp only [toggle]
    split <;> split <;> split <;> split <;>
      simp [exception,step,Fin.mul_assoc,Fin.mul_one,Fin.one_mul]
  simpa only [same,count] using at_most_two s.m s.n (a*s.u)

/-- Append any chosen subset of the four new primes to a previously built list. -/
def selected (q₂ q₃ q₄ q₅ : Nat) (s : List Nat) (mask : Fin 16) : List Nat :=
  let x := if mask.val.testBit 0 then q₂::s else s
  let y := if mask.val.testBit 1 then q₃::x else x
  let z := if mask.val.testBit 2 then q₄::y else y
  if mask.val.testBit 3 then q₅::z else z

private theorem selected_state {q₂ q₃ q₄ q₅ : Nat} (base : List Nat) (mask : Fin 16)
    (h₂ : i7 q₂=2) (h₃ : i7 q₃=3) (h₄ : i7 q₄=4) (h₅ : i7 q₅=5) :
    state (selected q₂ q₃ q₄ q₅ base mask) = toggle (state base) mask := by
  simp only [selected,toggle]
  split <;> split <;> split <;> split <;> simp [state,h₂,h₃,h₄,h₅]

/-- Count true mod-29 equality tests. Each selected chain may have its own
physical function, so the exponent being tested can be held fixed. -/
theorem chain_bound {q₂ q₃ q₄ q₅ a : Nat} {base : List Nat} (F : Fin 16→Nat→Nat)
    (h₂ : i7 q₂=2) (h₃ : i7 q₃=3) (h₄ : i7 q₄=4) (h₅ : i7 q₅=5)
    (chains : ∀mask,Chain (selected q₂ q₃ q₄ q₅ base mask) (F mask))
    (allowedQ : ∀mask,∀q∈selected q₂ q₃ q₄ q₅ base mask,allowed (i7 q)) (unit : i7 a≠0) :
    ((List.finRange 16).filter (fun mask=>i29 (F mask a)==1)).length≤2 := by
  have same (mask : Fin 16) : (i29 (F mask a)==1) = exception (toggle (state base) mask) (i7 a) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,exception,Bool.and_eq_true]
    rw [exact_exception (chains mask) (allowedQ mask) unit,selected_state base mask h₂ h₃ h₄ h₅]
  simpa only [same] using all_states (state base) (i7 a)

#print axioms all_states
#print axioms chain_bound

end MixedSevenFourToggle
