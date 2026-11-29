import MixedCyclotomicValue
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Squarefree

/-! A prime of each moving class 2 and 3 modulo 5 gives a four-way
partition with exactly three nonexceptional phases on every orbit. -/
namespace MixedPhaseQuarter
open Finset MixedCyclotomicPhase MixedCyclotomicTower MixedCyclotomicEleven
open MixedCyclotomicSignature (next start signature)

def setPhase (S : Finset ℕ) : Fin 5 := 3 * ∏ p∈S,weight (i5 p)
private theorem insertPhase {p : ℕ} {S : Finset ℕ} (fresh : p∉S) :
    setPhase (insert p S)=setPhase S*weight (i5 p) := by
  rw [setPhase,prod_insert fresh,setPhase]
  ac_rfl
private theorem phaseUnit (S : Finset ℕ) : setPhase S≠0 := by
  classical
  induction S using Finset.induction_on with
  | empty => decide
  | insert p S fresh ih =>
    rw [insertPhase fresh]
    exact (by decide +kernel : ∀x y : Fin 5,x≠0 → x*weight y≠0) _ _ ih

private def mark (a t : Fin 5) : ℕ := if t≠a then 1 else 0
private theorem four : ∀a x : Fin 5,a≠0 → x≠0 →
    (mark a x+mark a (x*4))+(mark a (x*2)+mark a ((x*4)*2))=3 := by decide +kernel

theorem quarter (V : Finset ℕ) {q r : ℕ} (q2 : i5 q=2) (r3 : i5 r=3)
    (hq : q∉V) (hr : r∉V) (a : Fin 5) (ha : a≠0) :
    (((insert q (insert r V)).powerset).filter (fun S=>setPhase S≠a)).card=3*2^V.card := by
  classical
  have ne : q≠r := fun eq=>by rw [eq,r3] at q2; contradiction
  have qnot : q∉insert r V := by simp [ne,hq]
  trans ∑ S∈(insert q (insert r V)).powerset,mark a (setPhase S)
  · simpa only [mark,Nat.cast_id] using (Finset.sum_boole (R:=ℕ)
      (fun S=>setPhase S≠a) (insert q (insert r V)).powerset).symm
  rw [sum_powerset_insert qnot,sum_powerset_insert hr,sum_powerset_insert hr]
  simp only [←sum_add_distrib]
  calc
    _ = ∑ _S∈V.powerset,(3:ℕ) := by
      apply sum_congr rfl
      intro S hS
      have sub := mem_powerset.mp hS
      have qs : q∉S := fun h=>hq (sub h)
      have rs : r∉S := fun h=>hr (sub h)
      have qi : q∉insert r S := by simp [ne,qs]
      rw [insertPhase qi,insertPhase qs,insertPhase rs,q2,r3]
      exact four _ _ ha (phaseUnit S)
    _ = _ := by simp [Nat.mul_comm]

private theorem listed (S : Finset ℕ) (good : ∀p∈S,p.Prime ∧ p≠2 ∧ allowed (i5 p)) :
    ∃qs : List ℕ, Fresh qs (2*∏p∈S,p) ∧ (∀p∈qs,allowed (i5 p)) ∧ phase qs=setPhase S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨[],by simpa using Fresh.base,by simp,by simp [setPhase,phase]⟩
  | insert p S hp ih =>
    obtain ⟨pr,odd,move⟩ := good p (mem_insert_self ..)
    have remain := fun t (ht : t∈S)=>good t (mem_insert_of_mem ht)
    obtain ⟨qs,prev,allowedQs,eq⟩ := ih remain
    have fresh : ¬p∣2*∏t∈S,t := by
      intro div
      rcases pr.dvd_mul.mp div with small|big
      · exact odd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp small)
      · obtain ⟨t,ht,hd⟩ := (pr.prime.dvd_finsetProd_iff id).mp big
        have same : p=t := (Nat.prime_dvd_prime_iff_eq pr (remain t ht).1).mp hd
        exact hp (by simpa [same] using ht)
    refine ⟨p::qs,?_,?_,?_⟩
    · simpa only [prod_insert hp,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
        Fresh.step prev pr fresh
    · intro b hb
      rcases List.mem_cons.mp hb with eq|h
      · simpa [eq] using move
      · exact allowedQs b h
    · rw [phase,eq,insertPhase hp]

private theorem mixed_of_pair {q r : ℕ} {qs : List ℕ}
    (all : ∀p∈q::r::qs,allowed (i5 p)) : Mixed (q::r::qs) := by
  induction qs generalizing q r with
  | nil => exact Mixed.pair (all _ (by simp)) (all _ (by simp))
  | cons s ss ih => exact Mixed.more (all _ (by simp)) (ih (fun p hp=>all p (by simp [hp])))

theorem actual {S : Finset ℕ} {a : ℕ} (a3 : i5 a=3)
    (good : ∀p∈S,p.Prime ∧ p≠2 ∧ allowed (i5 p)) (marked : setPhase S≠3) :
    (∏p∈S,p)≠1 ∧ value (2*∏p∈S,p) (257^a)%11≠1 := by
  have primes := fun p (hp : p∈S)=>(good p hp).1
  have nonempty : S≠∅ := by
    intro h; subst S
    exact marked (by simp [setPhase])
  have nonbase : (∏p∈S,p)≠1 := by
    intro one
    have h := Nat.primeFactors_prod primes
    rw [one] at h
    exact nonempty (by simpa using h.symm)
  refine ⟨nonbase,?_⟩
  obtain ⟨qs,f,allowedQs,eq⟩ := listed S good
  have unit : i5 a≠0 := by rw [a3]; decide
  have neq : i5 a≠phase qs := by rw [a3,eq]; exact Ne.symm marked
  cases qs with
  | nil => exact False.elim (neq (by simpa [phase] using a3))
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
      have t := value_exception f (mixed_of_pair allowedQs) unit
      intro bad
      apply neq
      apply t.1.mp
      exact Fin.ext bad

/-- Every multiplier with a prime dividing it in each moving class admits this
many distinct nonbase divisors certifiably nontrivial modulo 11. Further
prime factors and multiplicities in the multiplier are unrestricted. -/
theorem witnesses {u a q r : ℕ} (hu : u≠0) (V : Finset ℕ)
    (q2 : i5 q=2) (r3 : i5 r=3) (hq : q∉V) (hr : r∉V) (a3 : i5 a=3)
    (inside : insert q (insert r V)⊆u.primeFactors)
    (moving : ∀p∈insert q (insert r V),p≠2 ∧ allowed (i5 p)) :
    ∃D : Finset ℕ,D⊆u.divisors ∧ D.card=3*2^V.card ∧
      ∀d∈D,d≠1 ∧ value (2*d) (257^a)%11≠1 := by
  classical
  let W := insert q (insert r V)
  let A := W.powerset.filter (fun S=>setPhase S≠3)
  let f := fun S : Finset ℕ=>∏p∈S,p
  have valid {S : Finset ℕ} (h : S∈A) : S⊆W ∧ setPhase S≠3 := by
    obtain ⟨pow,mark⟩ := mem_filter.mp h
    exact ⟨mem_powerset.mp pow,mark⟩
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
    · exact quarter V q2 r3 hq hr 3 (by decide)
    · intro S hs T ht same
      exact (recov hs).symm.trans ((congrArg Nat.primeFactors same).trans (recov ht))
  · intro d hd
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hd
    exact actual a3 (fun p hp=>⟨pr hs p hp,moving p ((valid hs).1 hp)⟩) (valid hs).2

#print axioms witnesses
#print axioms quarter
#print axioms actual
end MixedPhaseQuarter
