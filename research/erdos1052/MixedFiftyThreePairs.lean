import MixedCyclotomicSignature

/-! Each cyclotomic quotient updates a thirteen-entry residue table. This
computes the exact mod-53 signature, at sources divisible by four for every prime class. -/
namespace MixedFiftyThreePairs
open MixedCyclotomicSignature (Chain)
abbrev i13 (n : Nat) : Fin 13 := ⟨n%13,Nat.mod_lt _ (by decide)⟩
abbrev i53 (n : Nat) : Fin 53 := ⟨n%53,Nat.mod_lt _ (by decide)⟩
abbrev Sig := Fin 13 → Fin 53
def start (a : Fin 13) : Fin 53 := i53 (4362470401^a.val+1)
def next (q : Fin 13) (f : Sig) (a : Fin 13) : Fin 53 := f (a*q) * (f a)^51
def table : List Nat → Sig
  | [] => start
  | q::qs => next (i13 q) (table qs)

set_option maxHeartbeats 3000000 in
private theorem cancel (x y z : Fin 53) (unit : y≠0) (eq : x*y=z) : x=z*y^51 := by
  rw [←eq]
  exact (by decide +kernel : ∀x y : Fin 53,y≠0 → x=x*y*y^51) x y unit
private theorem nonzero : ∀ x y : Fin 53, x≠0 → y≠0 → x*y^51≠0 := by decide +kernel
private theorem base_value (a : Nat) : i53 (4362470401^a+1)=start (i13 a) := by
  apply Fin.ext
  change (4362470401^a+1)%53=(4362470401^(a%13)+1)%53
  have z := Nat.mod_add_div a 13
  have h : 4362470401^a%53=4362470401^(a%13)%53 := by
    calc
      4362470401^a%53 = (4362470401^(a%13)*((4362470401^13)^(a/13)))%53 := by rw [←Nat.pow_mul,←Nat.pow_add,z]
      _ = _ := by rw [Nat.mul_mod,Nat.pow_mod (4362470401^13),show 4362470401^13%53=1 by decide,Nat.one_pow]; simp
  rw [Nat.add_mod,h,←Nat.add_mod]

theorem units (qs : List Nat) (a : Fin 13) : table qs a ≠ 0 := by
  induction qs generalizing a with
  | nil => exact (by decide +kernel : ∀x : Fin 13,start x≠0) a
  | cons q qs ih => exact nonzero _ _ (ih _) (ih _)

theorem signature {qs F} (chain : Chain qs F) (a : Nat) : i53 (F (4*a))=table qs (i13 a) := by
  induction chain generalizing a with
  | base => simpa only [Nat.pow_mul,show 257^4=4362470401 by decide,table] using base_value a
  | @step qs F G q prev eq ih =>
    have h : i53 (G (4*a))*i53 (F (4*a))=i53 (F (4*(a*q))) := by
      apply Fin.ext
      change ((G (4*a)%53)*(F (4*a)%53))%53=F (4*(a*q))%53
      rw [←Nat.mul_mod,eq (4*a),Nat.mul_assoc]
    have product : i13 (a*q)=i13 a*i13 q := Fin.ext (Nat.mul_mod _ _ _)
    rw [ih,ih,product] at h
    exact cancel _ _ _ (units _ _) h


private def codes : Array (Array (Fin 13)) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,11,0,0,0,0,9,0,0,0,0,0],#[0,0,0,0,0,0,5,0,0,0,0,4,0],#[0,0,0,0,5,0,0,0,0,0,7,0,0],#[0,0,0,0,0,6,0,0,4,0,0,0,0],#[0,0,0,5,0,0,0,0,0,2,0,0,0],#[0,0,9,0,0,0,0,5,0,0,0,0,0],#[0,0,0,0,0,4,0,0,7,0,0,0,0],#[0,0,0,0,0,0,2,0,0,0,0,12,0],#[0,0,0,0,7,0,0,0,0,0,2,0,0],#[0,0,0,4,0,0,0,0,0,12,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0]]

/-- Zero means that every nonzero phase is obstructed. -/
def code (q r : Fin 13) := (codes[q.val]!)[r.val]!
set_option maxHeartbeats 8000000 in
theorem exact_phase : ∀q r a : Fin 13,1<q.val → 1<r.val → a≠0 →
    (next q (next r start) a=1 ↔ a=code q r) := by decide +kernel

theorem actual {q r a F} (ch : Chain [q,r] F) (hq : 1<(i13 q).val) (hr : 1<(i13 r).val)
    (unit : i13 a≠0) : i53 (F (4*a))=1 ↔ i13 a=code (i13 q) (i13 r) := by
  rw [signature ch]
  exact exact_phase _ _ _ hq hr unit

def pairCount (good : Bool) : Nat :=
  ((List.finRange 13).map (fun q=>((List.finRange 13).filter (fun r=>
    (1<q.val) && (q.val≤r.val) && ((code q r==0)==good))).length)).sum

theorem count : pairCount true=53 ∧ pairCount false=13 := by decide +kernel
theorem six_six : code 6 6=0 := by decide +kernel

#print axioms actual
#print axioms count
end MixedFiftyThreePairs
