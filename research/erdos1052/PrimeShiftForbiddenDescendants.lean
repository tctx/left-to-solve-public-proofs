import PrimeQuotientShiftObstructions

namespace PrimeShiftForbiddenDescendants
open Finset

/-- A finite obstruction chain for an ordinary prime divisor of a shift. -/
inductive Forbidden : ℕ → Prop
  | negative {q : ℕ} : q.Prime → q≠2 → q≠5 → q≠257 → q%3=2 → Forbidden q
  | child {q r : ℕ} : q.Prime → q≠2 → q≠257 → r∣q+1 → Forbidden r → Forbidden q

theorem excluded {P : Finset ℕ} {m e q : ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^m+1)*(1+257^e)*(∏p∈P,(p+1))=2^(m+1)*257^e*(∏p∈P,p))
    (h5 : 5∈P) (chain : Forbidden q) : ∀x∈P,¬q∣x+1 := by
  have core (r : ℕ) (rp : r.Prime) (rd : r∣257^e) : r∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp (by norm_num : Nat.Prime 257)).mp (rp.dvd_of_dvd_pow rd))
  obtain ⟨closed,_,_,_,_,_,_,_⟩ := OriginalSupply.facts
    (fun p h => ⟨(hP p h).1,(hP p h).2.1⟩) core bal
  induction chain with
  | negative qp q2 q5 away neg =>
    exact fun x hx => PrimeQuotientShiftObstructions.exclusions hP bal h5 hx qp q2 q5 away neg
  | @child q r qp q2 away dr _ ih =>
    exact fun x hx dq => ih q (closed q qp q2 (by simpa using away) x hx dq) dr

theorem no_ordinary_quotient {P : Finset ℕ} {m e l f q d r : ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^m+1)*(1+257^e)*(∏p∈P,(p+1))=2^(m+1)*257^e*(∏p∈P,p))
    (h5 : 5∈P) (seed : 257*f=256^l+1) (chain : Forbidden q) (cop : Nat.Coprime q 257)
    (cycle : 256^d ≡ 1 [MOD q]) (hit : q∣256^r+258) (res : l%d=r) : f∉P := by
  intro hf
  exact excluded hP bal h5 chain f hf (PrimeQuotientShiftObstructions.shifted_dvd seed cop cycle hit res)

#print axioms no_ordinary_quotient
end PrimeShiftForbiddenDescendants
