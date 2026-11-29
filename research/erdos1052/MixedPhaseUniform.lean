import MixedPhaseQuarter

/-! For every nonzero exponent class, at most one extra base label is lost. -/
namespace MixedPhaseQuarter
open Finset MixedCyclotomicPhase MixedCyclotomicTower MixedCyclotomicEleven
open MixedCyclotomicSignature (next start signature)
open private MixedPhaseQuarter.listed MixedPhaseQuarter.mixed_of_pair from MixedPhaseQuarter

private theorem empty_index {n : ℕ} (h : Fresh [] n) : n=2 := by cases h; rfl

private theorem actual_unit {S : Finset ℕ} {a : ℕ} (unit : i5 a≠0) (nonempty : S≠∅)
    (good : ∀p∈S,p.Prime ∧ p≠2 ∧ allowed (i5 p)) (marked : setPhase S≠i5 a) :
    (∏p∈S,p)≠1 ∧ value (2*∏p∈S,p) (257^a)%11≠1 := by
  have primes := fun p (hp : p∈S)=>(good p hp).1
  have nonbase : (∏p∈S,p)≠1 := by
    intro one
    have h := Nat.primeFactors_prod primes
    rw [one] at h
    exact nonempty (by simpa using h.symm)
  refine ⟨nonbase,?_⟩
  obtain ⟨qs,f,allowedQs,eq⟩ := MixedPhaseQuarter.listed S good
  have neq : i5 a≠phase qs := by rw [eq]; exact Ne.symm marked
  cases qs with
  | nil =>
    have idx := empty_index f
    exact False.elim (nonbase (by omega))
  | cons q qs =>
    cases qs with
    | nil =>
      have v := signature (source_chain f) a
      have finite : ∀b c : Fin 5,b≠0 → allowed c → next c start b≠1 := by decide +kernel
      have h := finite _ _ unit (allowedQs q (by simp))
      intro bad
      apply h
      have one : i11 (value _ (257^a))=1 := Fin.ext bad
      simpa only [v,MixedCyclotomicSignature.table] using one
    | cons r rs =>
      have t := value_exception f (MixedPhaseQuarter.mixed_of_pair allowedQs) unit
      intro bad
      apply neq
      apply t.1.mp
      exact Fin.ext bad

theorem uniform_witnesses {u a q r : ℕ} (hu : u≠0) (V : Finset ℕ)
    (q2 : i5 q=2) (r3 : i5 r=3) (hq : q∉V) (hr : r∉V) (unit : i5 a≠0)
    (inside : insert q (insert r V)⊆u.primeFactors)
    (moving : ∀p∈insert q (insert r V),p≠2 ∧ allowed (i5 p)) :
    ∃D : Finset ℕ,D⊆u.divisors ∧ 3*2^V.card≤D.card+1 ∧
      ∀d∈D,d≠1 ∧ value (2*d) (257^a)%11≠1 := by
  classical
  let W := insert q (insert r V)
  let B := W.powerset.filter (fun S=>setPhase S≠i5 a)
  let A := B.erase ∅
  let f := fun S : Finset ℕ=>∏p∈S,p
  have valid {S : Finset ℕ} (h : S∈A) : S⊆W ∧ setPhase S≠i5 a ∧ S≠∅ := by
    obtain ⟨nonempty,b⟩ := mem_erase.mp h
    obtain ⟨pow,mark⟩ := mem_filter.mp b
    exact ⟨mem_powerset.mp pow,mark,nonempty⟩
  have pr {S : Finset ℕ} (h : S∈A) : ∀p∈S,p.Prime := fun p hp=>
    (Nat.mem_primeFactors.mp (inside ((valid h).1 hp))).1
  have recov {S : Finset ℕ} (h : S∈A) : (f S).primeFactors=S := Nat.primeFactors_prod (pr h)
  refine ⟨A.image f,?_,?_,?_⟩
  · intro d hd
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hd
    apply Nat.mem_divisors.mpr
    exact ⟨(Finset.prod_dvd_prod_of_subset _ _ _ ((valid hs).1.trans inside)).trans
      (Nat.prod_primeFactors_dvd u),hu⟩
  · rw [card_image_of_injOn]
    · have count : B.card=3*2^V.card := quarter V q2 r3 hq hr _ unit
      have small : B.card≤A.card+1 := by
        by_cases empty : ∅∈B
        · rw [show A.card=B.card-1 from card_erase_of_mem empty]; omega
        · simp [A,erase_eq_of_notMem empty]
      omega
    · intro S hs T ht same
      exact (recov hs).symm.trans ((congrArg Nat.primeFactors same).trans (recov ht))
  · intro d hd
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hd
    exact actual_unit unit (valid hs).2.2 (fun p hp=>⟨pr hs p hp,moving p ((valid hs).1 hp)⟩) (valid hs).2.1

#print axioms uniform_witnesses
end MixedPhaseQuarter
