import K19OuterWitness
namespace K19OuterWitness
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def ChildClosed (X : Finset ℕ) (h : ℕ) : Prop :=
  ∀q p,p∈X → q.Prime → q≠2 → q≠257 → q∣p+1 → q≤h → q∈X

theorem child_of_balance {P F : Finset ℕ} {a e h : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (sub : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F) : ChildClosed (F.filter (·≤h)) h := by
  have hpr : ∀p∈P,p.Prime ∧ p≠2 := fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩
  have hk : ∀w:ℕ,w.Prime → w∣257^e → w∈({257}:Finset ℕ) :=
    fun w hw hd=>mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hw (by norm_num)).mp (hw.dvd_of_dvd_pow hd))
  obtain ⟨inside,_⟩ := facts hpr hk bal
  intro q p hp prime q2 qz dvd le
  have pf := (mem_filter.mp hp).1
  exact mem_filter.mpr ⟨closed p pf q (inside q prime q2 (by simpa using qz) p (sub pf) dvd) dvd,le⟩

theorem missing {X K Q h} (closed : ChildClosed X h) (q p : ℕ)
    (pq : q.Prime) (known : p∈K ∧ q∉Q) (shape : q≠2 ∧ q≠257 ∧ q∣p+1 ∧ q≤h) :
    Reject X K Q := fun forced possible => known.2 (possible (closed q p (forced known.1) pq
      shape.1 shape.2.1 shape.2.2.1 shape.2.2.2))

/-- Any ordinary prime dividing the uncovered factor would have to appear in Q. -/
theorem missing_factor {X K Q h} (closed : ChildClosed X h) (m p : ℕ)
    (parent : p ∈ K) (shape : 1 < m ∧ (¬ 2 ∣ m) ∧ (¬ 257 ∣ m) ∧ m ∣ p+1 ∧ m ≤ h)
    (absent : ∀ q ∈ Q, ¬ q ∣ m) : Reject X K Q := by
  intro forced possible
  obtain ⟨large,odd,ordinary,dvd,bound⟩ := shape
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hd := Nat.minFac_dvd m
  have ht : m.minFac≠2 := fun eq => odd (eq ▸ hd)
  have hz : m.minFac≠257 := fun eq => ordinary (eq ▸ hd)
  have le : m.minFac ≤ m := Nat.le_of_dvd (by omega) hd
  exact absent _ (possible (closed _ p (forced parent) hp ht hz (hd.trans dvd) (le.trans bound))) hd

#print axioms missing_factor
#print axioms child_of_balance
end K19OuterWitness
