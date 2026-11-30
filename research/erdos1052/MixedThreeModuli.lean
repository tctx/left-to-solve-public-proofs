import MixedSevenUnion
import MixedNineteenExact

/-! All three tests can be run on the prime factors of the divisor label.
The exponent enters through arithmetic modulo 5, 9 and 7. -/
namespace MixedCyclotomicComputableBudget
open Finset LargestChildForest BinaryFibreFactorization UniqueFactorizationMonoid MixedCyclotomicEleven
open private MixedSevenUnion.fresh_list from MixedSevenUnion

def core (d : ℕ) := ∏ p∈d.primeFactors,p

private theorem core_eq (d : ℕ) : core d=radical d := (Nat.radical_eq_prod_primeFactors (n:=d)).symm

private theorem fresh {d : ℕ} (odd : Odd d) :
    Fresh (core d).primeFactorsList (2*core d) := by
  rw [core_eq]
  have sf : Squarefree (radical d) := squarefree_radical
  have oddRad : Odd (radical d) := Odd.of_dvd_nat odd radical_dvd_self
  have f := MixedSevenUnion.fresh_list (radical d).primeFactorsList sf.nodup_primeFactorsList (by
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactorsList hp,?_⟩
    have div := Nat.dvd_of_mem_primeFactorsList hp
    intro eq; subst p
    obtain ⟨b,hb⟩ := oddRad
    omega)
  simpa only [Nat.prod_primeFactorsList sf.ne_zero] using f

/-- Here k is the shift after removing a single initial factor of two. -/
def reports (k d : ℕ) : Fin 11 × Fin 19 × Fin 29 :=
  let cs := (core d).primeFactorsList
  let w := d/core d
  (MixedCyclotomicSignature.table cs (MixedCyclotomicTower.i5 (2^(k+1)*w)),
   MixedNineteenExact.table cs (MixedNineteenExact.i9 (2^k*w)),
   MixedSevenExact.table cs (MixedSevenExact.i7 (2^(k+1)*w)))

theorem exact_reports {d : ℕ} (odd : Odd d) (k : ℕ) :
    let F := fibre (257^(2^(k+1))) d
    reports k d=(MixedCyclotomicTower.i11 F,MixedNineteenExact.i19 F,MixedSevenExact.i29 F) := by
  have hd : 0<d := by obtain ⟨n,h⟩ := odd; omega
  let w := d/core d
  have reduction : fibre (257^(2^(k+1))) d =
      value (2*core d) (257^((2^(k+1))*w)) := by
    dsimp only [w]
    rw [core_eq]
    simpa only [pow_mul,fibre,value] using fibre_radical (257^(2^(k+1))) hd
  have chain := source_chain (fresh odd)
  have h11 := MixedCyclotomicSignature.signature chain (2^(k+1)*w)
  have h19 := MixedNineteenExact.signature chain (2^k*w)
  have h29 := MixedSevenExact.signature chain (2^(k+1)*w)
  rw [←Nat.mul_assoc,←Nat.pow_succ'] at h19
  change reports k d = _
  rw [reduction]
  exact Prod.ext h11.symm (Prod.ext h19.symm h29.symm)

def witnesses (k u : ℕ) := u.divisors.filter (fun d=>d≠1 ∧ reports k d ≠ (1,1,1))

theorem leaves {a k u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^(k+1)*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^(k+1)*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 18≤k) (hu : Odd u) :
    u.divisors.card+1+(witnesses k u).card≤(P.filter (fun p=>children P p=∅)).card := by
  classical
  have setEq : witnesses k u = MixedSevenUnion.obstructed (k+1) u := by
    ext d
    simp only [witnesses,MixedSevenUnion.obstructed,mem_filter]
    constructor
    · rintro ⟨mem,ne,test⟩
      refine ⟨mem,ne,?_⟩
      rw [exact_reports (Odd.of_dvd_nat hu (Nat.dvd_of_mem_divisors mem)) k] at test
      by_contra! h
      exact test (Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2)))
    · rintro ⟨mem,ne,test⟩
      refine ⟨mem,ne,?_⟩
      rw [exact_reports (Odd.of_dvd_nat hu (Nat.dvd_of_mem_divisors mem)) k]
      intro all
      have v11 := congrArg (fun t : Fin 11 × Fin 19 × Fin 29=>t.1.val) all
      have v19 := congrArg (fun t : Fin 11 × Fin 19 × Fin 29=>t.2.1.val) all
      have v29 := congrArg (fun t : Fin 11 × Fin 19 × Fin 29=>t.2.2.val) all
      exact test.elim (fun h=>h v11) (fun branch=>branch.elim (fun h=>h v19) (fun h=>h v29))
  rw [setEq]
  exact MixedSevenUnion.full_budget pr bal seed (by omega) hu

/-- Two primes outside 1 modulo 315 can jointly escape all three local
tests. This identity holds at every even dyadic source. -/
theorem blind_spot (k : ℕ) :
    let F := fibre (257^(2^(k+1))) (19*71)
    F%11=1 ∧ F%19=1 ∧ F%29=1 := by
  have odd : Odd (19*71:ℕ) := ⟨674,rfl⟩
  have reportsEq := exact_reports odd k
  have core1349 : (core (19*71)).primeFactorsList=[19,71] := by decide +kernel
  have h11 : ∀i : Fin 5,MixedCyclotomicSignature.table [19,71] i=1 := by decide +kernel
  have h19 : ∀i : Fin 9,MixedNineteenExact.table [19,71] i=1 := by decide +kernel
  have h29 : ∀i : Fin 7,MixedSevenExact.table [19,71] i=1 := by decide +kernel
  simp only [reports,core1349,h11,h19,h29] at reportsEq
  exact ⟨congrArg (fun t : Fin 11 × Fin 19 × Fin 29=>t.1.val) reportsEq.symm,
    congrArg (fun t : Fin 11 × Fin 19 × Fin 29=>t.2.1.val) reportsEq.symm,
    congrArg (fun t : Fin 11 × Fin 19 × Fin 29=>t.2.2.val) reportsEq.symm⟩

#print axioms blind_spot
#print axioms exact_reports
#print axioms leaves
end MixedCyclotomicComputableBudget

/- When every prime dividing the odd exponent multiplier is 2 modulo 3,
all divisor fibres force at least two ordinary leaves. -/
namespace MixedNineteenLeafBound
open Finset LargestChildForest BinaryFibreFactorization UniqueFactorizationMonoid MixedCyclotomicEleven
open private MixedSevenUnion.fresh_list from MixedSevenUnion

private theorem eligible (p : ℕ) (hp : p%3=2) : MixedNineteenExact.supported (MixedNineteenExact.i9 p) := by
  have h : p%9=2 ∨ p%9=5 ∨ p%9=8 := by omega
  rcases h with h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private theorem squarefree_cut {d x : ℕ} (sf : Squarefree d) (hd : Odd d) (ok : ∀p∈d.primeFactors,p%3=2)
    (phase : ¬9∣x) : fibre (257^(2*x)) d%19≠1 := by
  have f := MixedSevenUnion.fresh_list d.primeFactorsList sf.nodup_primeFactorsList (by
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactorsList hp,?_⟩
    have div := Nat.dvd_of_mem_primeFactorsList hp
    intro eq; subst p
    obtain ⟨b,hb⟩:=hd; omega)
  rw [Nat.prod_primeFactorsList sf.ne_zero] at f
  have nontriv := MixedNineteenExact.excludes (source_chain f) (fun p hp=>
    eligible p (ok p (Nat.mem_primeFactors.mpr (Nat.mem_primeFactorsList'.mp hp))))
    (a:=x) (fun z=>phase (Nat.dvd_of_mod_eq_zero (congrArg Fin.val z)))
  exact fun z=>nontriv (Fin.ext z)

theorem twice_divisor_count {a k u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 19≤k) (hu : Odd u)
    (ok : ∀p∈u.primeFactors,p%3=2) : 2*u.divisors.card≤(P.filter (fun p=>children P p=∅)).card := by
  classical
  have hu0 : u≠0 := by obtain ⟨m,hm⟩:=hu; omega
  have no3 : ¬3∣u := by
    intro dv
    have h := ok 3 (Nat.mem_primeFactors.mpr ⟨by decide,dv,hu0⟩)
    exact (by decide : (3:ℕ)%3≠2) h
  have all : u.divisors.erase 1 ⊆ MixedSevenUnion.obstructed k u := by
    rintro d hd
    obtain ⟨ne,mem⟩ := mem_erase.mp hd
    have div := Nat.dvd_of_mem_divisors mem
    have odd := Odd.of_dvd_nat hu div
    have pos := Nat.pos_of_mem_divisors mem
    have hpow : (2:ℕ)^k=2*2^(k-1) := by
      calc
        (2:ℕ)^k=2^((k-1)+1) := congrArg (fun n : ℕ=>2^n) (by omega)
        _=2*2^(k-1) := Nat.pow_succ'
    have nondiv : ¬9∣2^(k-1)*(d/radical d) := by
      intro dv
      have d3 := (by decide : 3∣9).trans dv
      rcases (by decide : Nat.Prime 3).dvd_mul.mp d3 with l|r
      · exact (by decide : ¬3∣2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow l)
      · exact no3 ((r.trans (Nat.div_dvd_of_dvd radical_dvd_self)).trans div)
    have move (p : ℕ) (hp : p∈(radical d).primeFactors) := ok p
      (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
        ((Nat.dvd_of_mem_primeFactors hp).trans radical_dvd_self).trans div,hu0⟩)
    have cut := squarefree_cut squarefree_radical (Odd.of_dvd_nat odd radical_dvd_self) move nondiv
    have reduction : fibre (257^(2^k)) d = fibre (257^(2*(2^(k-1)*(d/radical d)))) (radical d) := by
      rw [fibre_radical _ pos,←pow_mul,hpow,Nat.mul_assoc]
    exact mem_filter.mpr ⟨mem,ne,Or.inr (Or.inl (by simpa only [reduction] using cut))⟩
  have count := card_le_card all
  rw [card_erase_of_mem (Nat.mem_divisors.mpr ⟨one_dvd u,hu0⟩)] at count
  have pos : 0<u.divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd u,hu0⟩⟩
  have bound := MixedSevenUnion.full_budget pr bal seed hk hu
  omega

#print axioms twice_divisor_count
end MixedNineteenLeafBound
