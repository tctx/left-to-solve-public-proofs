import MixedCyclotomicSignature

/-! For a mixed squarefree index supported on primes congruent to 2 or 3
modulo 5, exactly one of the four unit exponent classes has residue one. -/
namespace MixedCyclotomicPhase
open MixedCyclotomicTower MixedCyclotomicSignature
def rows : Array (Array (Fin 11)) := #[#[1,1,3,5,3],#[1,1,4,9,4],#[1,1,5,4,5],#[1,1,9,3,9],#[1,3,1,9,9],#[1,3,3,1,5],#[1,3,5,3,1],#[1,4,1,5,5],#[1,4,4,1,9],#[1,4,9,4,1],#[1,5,1,3,3],#[1,5,4,5,1],#[1,5,5,1,4],#[1,9,1,4,4],#[1,9,3,9,1],#[1,9,9,1,3]]
def exceptions : Array (Fin 5) := #[1,1,1,1,2,3,4,2,3,4,2,4,3,2,4,3]
private def row (i : Fin 16) (a : Fin 5) := rows[i.val]![a.val]!
private def ex (i : Fin 16) := exceptions[i.val]!
abbrev allowed (q : Fin 5) := q=2 ∨ q=3
def weight (q : Fin 5) : Fin 5 := if q=2 then 2 else 4
def phase : List Nat → Fin 5
  | [] => 3
  | q::t => phase t * weight (i5 q)

private theorem first : ∀q r : Fin 5,allowed q → allowed r → ∃i : Fin 16,
    ex i=3*weight r*weight q ∧ ∀a : Fin 5,next q (next r start) a=row i a := by decide +kernel
private theorem step : ∀i : Fin 16,∀q : Fin 5,allowed q → ∃j : Fin 16,
    ex j=ex i*weight q ∧ ∀a : Fin 5,next q (row i) a=row j a := by decide +kernel
private theorem sole : ∀i : Fin 16,∀a : Fin 5,a≠0 → (row i a=1 ↔ a=ex i) := by decide +kernel
private theorem away : ∀i : Fin 16,ex i≠0 := by decide +kernel

inductive Mixed : List Nat → Prop
  | pair {q r : Nat} (hq : allowed (i5 q)) (hr : allowed (i5 r)) : Mixed [q,r]
  | more {q : Nat} {qs : List Nat} (hq : allowed (i5 q)) (old : Mixed qs) : Mixed (q::qs)

private theorem state {qs : List Nat} (h : Mixed qs) :
    ∃i : Fin 16,ex i=phase qs ∧ ∀a : Fin 5,table qs a=row i a := by
  induction h with
  | pair hq hr => exact first _ _ hq hr
  | more hq _ ih =>
    obtain ⟨i,eq,atI⟩ := ih
    obtain ⟨j,eq',atJ⟩ := step i _ hq
    refine ⟨j,eq'.trans (congrArg (fun x=>x*_) eq),?_⟩
    intro a
    change next _ _ _=_
    rw [show table _=row i from funext atI]
    exact atJ a

theorem exact_exception {qs F a} (mix : Mixed qs) (tower : Chain qs F) (unit : i5 a≠0) :
    (i11 (F a)=1 ↔ i5 a=phase qs) ∧ phase qs≠0 := by
  obtain ⟨i,eq,vals⟩ := state mix
  rw [signature tower,vals,←eq]
  exact ⟨sole _ _ unit,away i⟩

#print axioms exact_exception
end MixedCyclotomicPhase
