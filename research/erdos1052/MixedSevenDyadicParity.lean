import MixedSevenExact

namespace MixedSevenDyadicParity
open MixedSevenExact
open MixedCyclotomicSignature (Chain)

/-- Parity of the number of prime factors in class 3 modulo seven. -/
def classThree : List Nat → Fin 2
  | [] => 0
  | q::qs => classThree qs + (if i7 q=3 then 1 else 0)

private def parity (v : Fin 6) : Fin 2 := ⟨v.val%2,Nat.mod_lt _ (by decide)⟩
private def nonsquare (z : Fin 7) : Fin 2 := if z=1 ∨ z=2 ∨ z=4 then 0 else 1

private theorem transition : ∀sM sN : Fin 6,∀u r : Fin 7, allowed r → u≠0 →
    let s : State := ⟨sM,sN,u,false⟩
    nonsquare (step s r).u + parity (step s r).n =
      nonsquare u + parity sN + (if r=3 then 1 else 0) := by decide +kernel

private theorem transition_nonzero : ∀sM sN : Fin 6,∀u r : Fin 7,allowed r → u≠0 →
    (step ⟨sM,sN,u,false⟩ r).u≠0 := by decide +kernel

private theorem track (qs : List Nat) (eligible : ∀q∈qs,allowed (i7 q)) :
    (state qs).u≠0 ∧ nonsquare (state qs).u + parity (state qs).n = classThree qs := by
  induction qs with
  | nil => exact ⟨by decide,rfl⟩
  | cons q qs ih =>
    obtain ⟨unit,prev⟩ := ih (fun p h=>eligible p (List.mem_cons_of_mem q h))
    have ok := eligible q (by simp)
    exact ⟨transition_nonzero (state qs).m (state qs).n (state qs).u (i7 q) ok unit, (transition (state qs).m (state qs).n _ _ ok unit).trans
      (congrArg (fun x : Fin 2=>x+(if i7 q=3 then 1 else 0)) prev)⟩

private theorem dyadic (k : Nat) : i7 (2^k)=1 ∨ i7 (2^k)=2 ∨ i7 (2^k)=4 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : i7 (2^(k+1))=i7 (2^k)*2 := by
      apply Fin.ext
      exact Nat.mul_mod (2^k) 2 7
    rw [h]
    rcases ih with z|z|z <;> rw [z] <;> decide

private theorem parity_test : ∀m n : Fin 6,∀a u : Fin 7,(a=1 ∨ a=2 ∨ a=4) →
    3*m+n=4 → a*u=exceptionalAt m → nonsquare u+parity n=0 := by decide +kernel

/-- Every squarefree mixed chain with an odd number of primes congruent to
3 modulo 7 is nonexceptional for every dyadic exponent simultaneously. -/
theorem dyadic_obstruction {qs F} (ch : Chain qs F) (eligible : ∀q∈qs,allowed (i7 q))
    (odd : classThree qs=1) (k : Nat) : i29 (F (2^k))≠1 := by
  have sq := dyadic k
  have nz : i7 (2^k)≠0 := by rcases sq with z|z|z <;> rw [z] <;> decide
  intro one
  obtain ⟨lin,phase⟩ := (exact_exception ch eligible nz).mp one
  have even := parity_test _ _ _ _ sq lin phase
  rw [(track qs eligible).2,odd] at even
  contradiction

#print axioms dyadic_obstruction
end MixedSevenDyadicParity
