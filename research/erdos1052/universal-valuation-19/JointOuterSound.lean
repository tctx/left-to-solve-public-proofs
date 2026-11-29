import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.Tactic

/-! Verified outer support in the small-prime census. -/
namespace JointOuterSound
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
set_option maxRecDepth 10000

inductive Tree where
  | empty
  | node (left : Tree) (key value : ℕ) (right : Tree)
  deriving Inhabited

def keys : Tree → List ℕ
  | .empty => []
  | .node l k _ r => keys l ++ k :: keys r

def lookup (q : ℕ) : Tree → ℕ
  | .empty => 0
  | .node l k v r => if q<k then lookup q l else if q=k then v else lookup q r

theorem mem_of_lookup {q : ℕ} {t : Tree} (h : lookup q t ≠ 0) : q∈keys t := by
  induction t with
  | empty => simp [lookup] at h
  | node l k v r il ir =>
    simp only [lookup] at h
    by_cases lt : q<k
    · exact List.mem_append_left _ (il (by simpa [lt] using h))
    · by_cases eq : q=k
      · simp [keys,eq]
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (ir (by simpa [lt,eq] using h)))

def smallProducts (maxProd : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | q::qs =>
    let rest := smallProducts maxProd qs
    rest ++ (rest.map (q*·)).filter (· ≤ maxProd)

theorem includes (maxProd : ℕ) (L : List ℕ) (S : Finset ℕ) (hs : ∀ x∈S,x∈L)
    (positive : ∀ x∈S,0<x) (cap : ∏x∈S,x ≤ maxProd) :
    (∏x∈S,x) ∈ smallProducts maxProd L := by
  classical
  induction L generalizing S with
  | nil =>
    have h : S=∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by simpa using hs x hx)
    simp [h,smallProducts]
  | cons q qs ih =>
    by_cases hq : q∈S
    · let A := S.erase q
      have rest : ∀ x∈A,x∈qs := by
        intro x hx
        have h := hs x (mem_of_mem_erase hx)
        exact (List.mem_cons.mp h).resolve_left (ne_of_mem_erase hx)
      have eq : q*(∏x∈A,x)=∏x∈S,x := mul_prod_erase S (fun x=>x) hq
      have bnd : (∏x∈A,x) ≤ maxProd := (Nat.le_mul_of_pos_left _ (positive q hq)).trans (eq ▸ cap)
      have mem := ih A rest (fun x hx => positive x (mem_of_mem_erase hx)) bnd
      simp only [smallProducts,List.mem_append,List.mem_filter,List.mem_map,decide_eq_true_eq]
      exact Or.inr ⟨⟨_,mem,eq⟩,cap⟩
    · apply List.mem_append_left
      exact ih S (fun x hx => (List.mem_cons.mp (hs x hx)).resolve_left (fun h=>hq (h ▸ hx))) positive cap


structure Data where
  T : ℕ
  threshold : ℕ
  bmax : ℕ
  cmax : ℕ
  allow : Tree
  factors : Tree
  owned : List ℕ

def kept (r : Data) := keys r.allow
def basis (r : Data) := (kept r).filter (fun q=> !r.owned.contains q)

def smallMod : ℕ := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910

def good (r : Data) (p : ℕ) : Bool :=
  Nat.blt r.T p || Nat.ble p r.threshold || Nat.beq p 257 || !(Nat.beq (lookup p r.allow) 0) ||
    ((Nat.blt 1 (p.gcd smallMod) && Nat.blt (p.gcd smallMod) p) ||
    let q := lookup p r.factors
    Nat.blt 1 q && Nat.blt q p && Nat.beq (p%q) 0)

def shapes (r : Data) :=
  (List.range r.bmax).flatMap fun k => (List.range (r.cmax+1)).map fun j => 2^(k+1)*257^j

def certified (r : Data) : Bool :=
  (smallProducts ((r.T+1)/2) (basis r)).all (fun d => (shapes r).all (fun h => good r (h*d-1)))

theorem finite_census (r : Data) (cert : certified r=true) {S : Finset ℕ}
    (hs : ∀x∈S,x∈basis r) (positive : ∀x∈S,0<x) {b c p : ℕ}
    (hb:1≤b) (hb':b≤r.bmax) (hc:c≤r.cmax) (prime:p.Prime) (bound:p≤r.T)
    (floor:r.threshold<p) (noz:p≠257) (eq:p+1=2^b*257^c*∏x∈S,x) : p∈kept r := by
  have two : 2≤2^b := Nat.le_of_dvd (pow_pos (by decide) _) (dvd_pow_self 2 (by omega))
  have mult : 2≤2^b*257^c := (Nat.le_mul_of_pos_right _ (by positivity : 0<257^c)).trans' two
  have cap : ∏x∈S,x≤(r.T+1)/2 := by
    have := Nat.mul_le_mul_right (∏x∈S,x) mult
    omega
  have dm := includes _ (basis r) S hs positive cap
  have mem : 2^b*257^c∈shapes r := by
    apply List.mem_flatMap.mpr
    refine ⟨b-1,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨c,List.mem_range.mpr (by omega),?_⟩⟩
    rw [Nat.sub_add_cancel hb]
  have h := List.all_eq_true.mp (List.all_eq_true.mp cert _ dm) _ mem
  rw [←eq,Nat.add_sub_cancel] at h
  simp only [good,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,
    Bool.not_eq_true'] at h
  by_contra absent
  have no : lookup p r.allow=0 := by
    by_contra ne
    exact absent (mem_of_lookup ne)
  simp [no,noz,Nat.not_lt_of_ge bound,Nat.not_le_of_gt floor] at h
  rcases h with hg|hh
  · exact ((Nat.dvd_prime prime).mp (Nat.gcd_dvd_left p smallMod)).elim (by omega) (by omega)
  · have dv := Nat.dvd_of_mod_eq_zero hh.2
    exact ((Nat.dvd_prime prime).mp dv).elim (by omega) (by omega)

private theorem fact_pow_apply {p : ℕ} (hp : p.Prime) (e q : ℕ) :
    (p^e).factorization q = if p=q then e else 0 := by
  rw [hp.factorization_pow, Finsupp.single_apply]

private theorem fact_prod_primes {T : Finset ℕ} (hT : ∀ p∈T,p.Prime) (q : ℕ) :
    (∏ p∈T,p).factorization q = if q∈T then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => (hT p hp).ne_zero)]
  calc
    ∑ p∈T,p.factorization q = ∑ p∈T, if p=q then 1 else 0 := by
      apply sum_congr rfl
      intro p hp
      simpa only [pow_one] using fact_pow_apply (hT p hp) 1 q
    _ = _ := Finset.sum_ite_eq' T q (fun _ => 1)

private theorem grouped {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
    (hT : ∀ p∈T,p.Prime ∧ p≠2 ∧ p≠257)
    (hsupp : ∀ p, p.Prime → p≠2 → p≠257 → (p∣X ↔ p∈T))
    (hsimple : ∀ p∈T, ¬p^2∣X) :
    X = 2^X.factorization 2 * 257^X.factorization 257 * ∏ p∈T,p := by
  have prod_ne : ∏ p∈T,p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).1.ne_zero
  apply Nat.eq_of_factorization_eq hX (mul_ne_zero (by positivity) prod_ne)
  intro q
  rw [Nat.factorization_mul (by positivity) prod_ne, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    fact_pow_apply Nat.prime_two, fact_pow_apply (by norm_num : Nat.Prime 257),
    fact_prod_primes (fun p hp => (hT p hp).1)]
  by_cases q2 : q=2
  · subst q
    simp [show 2∉T from fun h => (hT 2 h).2.1 rfl]
  by_cases q257 : q=257
  · subst q
    simp [show 257∉T from fun h => (hT 257 h).2.2 rfl]
  simp only [Ne.symm q2,Ne.symm q257,if_false,add_zero,zero_add]
  by_cases hq : q∈T
  · rw [if_pos hq]
    have pr := (hT q hq).1
    have h1 := (pr.dvd_iff_one_le_factorization hX).mp ((hsupp q pr q2 q257).mpr hq)
    have h2 : ¬2 ≤ X.factorization q :=
      fun he => hsimple q hq ((pr.pow_dvd_iff_le_factorization hX).mpr he)
    omega
  · rw [if_neg hq]
    by_cases pr : q.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun h => hq ((hsupp q pr q2 q257).mp h))
    · exact Nat.factorization_eq_zero_of_not_prime X pr


theorem forest_census (r : Data) (cert : certified r = true) {P : Finset ℕ} (pr : ∀ p∈P,p.Prime ∧ p≠2)
    (closed : ∀p∈P,∀q : ℕ, q.Prime→q≠2→q≠257→q∣p+1→q∈P)
    (squarefree : ∀p∈P,∀q : ℕ, q.Prime→q≠2→q≠257→¬q*q∣p+1)
    (smaller : ∀p∈P,∀q : ℕ, q.Prime→q≠2→q∣p+1→q<p)
    (owned : ∀p∈P,p∉kept r→∀q∈r.owned,¬q∣p+1)
    (floor : ∀p∈P,p∉kept r → r.threshold<p) (noz : 257∉P)
    (bcap : r.T+1<2^(r.bmax+1)) (ccap : r.T+1<257^(r.cmax+1)) :
    ∀p∈P,p≤r.T→p∈kept r := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp bound
    by_contra bad
    let X := (p+1).primeFactors.filter (fun r => r≠2 ∧ r≠257)
    have props (r) (hr:r∈X) : r.Prime ∧ r≠2 ∧ r≠257 := by
      obtain ⟨hF,ha⟩ := Finset.mem_filter.mp hr
      exact ⟨Nat.prime_of_mem_primeFactors hF,ha⟩
    have dvd (r) (hr:r∈X) : r∣p+1 := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hr).1
    have inbasis : ∀q∈X,q∈basis r := by
      intro q hq
      obtain ⟨pq,q2,q257⟩ := props _ hq
      have div := dvd _ hq
      have lt := smaller _ hp _ pq q2 div
      have hR := ih q lt (closed _ hp _ pq q2 q257 div) (lt.trans_le bound).le
      have notsmall : q∉r.owned := fun h => owned _ hp bad q h div
      simp [basis,hR,notsmall]
    let b := (p+1).factorization 2
    let c := (p+1).factorization 257
    have exact_shift : p+1=2^b*257^c*∏q∈X,q := grouped (by omega) props
      (fun q hq h2 hz=> by
        simp only [X,Finset.mem_filter,Nat.mem_primeFactors]
        constructor
        · intro hd; exact ⟨⟨hq,hd,by omega⟩,h2,hz⟩
        · exact fun h=>h.1.2.1)
      (fun q hq h => squarefree _ hp q (props q hq).1 (props q hq).2.1 (props q hq).2.2 (by simpa [pow_two] using h))
    have bpos : 1≤b := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : p+1≠0)).mp (by
      obtain ⟨v,hv⟩ := (pr _ hp).1.odd_of_ne_two (pr _ hp).2
      exact ⟨v+1,by omega⟩)
    have capb : 2^b≤p+1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ _)
    have capc : 257^c≤p+1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ _)
    have bmax : b≤r.bmax := by
      by_contra! no
      have h := Nat.pow_le_pow_right (by decide : 0<2) no
      omega
    have cmax : c≤r.cmax := by
      by_contra! no
      have h := Nat.pow_le_pow_right (by decide : 0<257) no
      omega
    exact bad (finite_census r cert inbasis (fun x hx=>(props _ hx).1.pos) bpos bmax cmax
      (pr _ hp).1 bound (floor p hp bad) (fun eq=>noz (eq ▸ hp)) exact_shift)

#print axioms forest_census
end JointOuterSound
