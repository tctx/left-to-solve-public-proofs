import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- Uses the public path estimate of @adammcarter and the 1783 cases identified in project PRs #54070 and #70775. -/
namespace Whole257CutTail
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
abbrev B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
abbrev mass (p : ℕ) : ℚ := 1+1/(p:ℚ)
abbrev T : ℕ := 1048576

private theorem fixed_fibre {L : Finset ℕ} {j s : ℕ} (H : 3 ≤ 2^s * 257^j)
    (low : 2^s*257^j ≤ T) (shape : ∀ x ∈ L, ∃ k, x+1=2^k*257^j)
    (large : ∀ x ∈ L, T<x) :
    (∏ x ∈ L, B x) ≤ ((2^s*257^j : ℕ):ℚ)/(((2^s*257^j : ℕ):ℚ)-2) := by
  apply fiber_bound H
  intro x hx
  obtain ⟨k,h⟩ := shape x hx
  have hs : s<k := by
    by_contra! hk
    have := Nat.mul_le_mul_right (257^j) (Nat.pow_le_pow_right (by decide : 0<2) hk)
    have := large x hx
    omega
  refine ⟨k-s,by omega,?_⟩
  rw [h,←mul_assoc,←pow_add,Nat.sub_add_cancel hs.le]

theorem smooth_large {L : Finset ℕ} (large : ∀ x ∈ L,T<x)
    (shape : ∀ x ∈ L, ∃ k j : ℕ, 1≤k ∧ x+1=2^k*257^j) :
    (∏ x ∈ L,B x) ≤ (1048576:ℚ)/1048564 := by
  classical
  choose! k j h using shape
  let F (n : ℕ) := L.filter fun x => j x = n
  let R := L.filter fun x => 3 ≤ j x
  have split : (∏ x ∈ L,B x) = (∏ x ∈ F 0,B x)*(∏ x ∈ F 1,B x)*
      (∏ x ∈ F 2,B x)*(∏ x ∈ R,B x) := by
    have bucket : ∀ n, (L.filter fun x => n ≤ j x) =
        (F n) ∪ (L.filter fun x => n+1 ≤ j x) := by
      intro n; ext x
      simp only [F, mem_union, mem_filter]
      constructor
      · rintro ⟨hx,hle⟩
        by_cases he : j x=n
        · exact Or.inl ⟨hx,he⟩
        · exact Or.inr ⟨hx,by omega⟩
      · rintro (⟨hx,he⟩|⟨hx,he⟩) <;> exact ⟨hx,by omega⟩
    have step (n : ℕ) : (∏ x ∈ L.filter (fun x => n ≤ j x),B x) =
        (∏ x ∈ F n,B x)*(∏ x ∈ L.filter (fun x => n+1 ≤ j x),B x) := by
      rw [bucket n, prod_union]
      exact disjoint_left.mpr fun x ha hb => by
        have := (mem_filter.mp (show x∈ L.filter (fun x=> j x=n) from ha)).2
        have := (mem_filter.mp hb).2
        omega
    have h0 := step 0
    simp only [Nat.zero_le,filter_true, Nat.zero_add] at h0
    rw [h0,step 1,step 2]
    change _ = _ * ∏ x ∈ L.filter (fun x=>3≤j x),B x
    ring
  have fixed (n s : ℕ) (h1 : 3 ≤ 2^s*257^n) (h2 : 2^s*257^n≤T) :=
    fixed_fibre (L:=F n) h1 h2 (fun x hx => by
      obtain ⟨hxL,he⟩ := mem_filter.mp (show x∈ L.filter (fun x=>j x=n) from hx)
      exact ⟨k x,he ▸ (h x hxL).2⟩) (fun x hx => large x (mem_filter.mp hx).1)
  have a := fixed 0 20 (by decide) (by decide)
  have b := fixed 1 11 (by decide) (by decide)
  have c := fixed 2 3 (by decide) (by decide)
  have d := zleaf_bound (z:=257) (by decide) 3 (by decide) R (fun x hx =>
    ⟨k x,j x,(h x (mem_filter.mp hx).1).1,(mem_filter.mp hx).2,(h x (mem_filter.mp hx).1).2⟩)
  have nonneg {K : Finset ℕ} (hK : K ⊆ L) : 0 ≤ ∏ x ∈ K,B x :=
    prod_nonneg fun x hx => B_nonneg (by have := large x (hK hx); omega)
  have hB := mul_le_mul a b (nonneg (filter_subset _ _)) (by norm_num)
  have hC := mul_le_mul hB c (nonneg (filter_subset _ _)) (by norm_num)
  have hD := mul_le_mul hC d (nonneg (filter_subset _ _)) (by norm_num)
  rw [split]
  exact hD.trans (by norm_num)

theorem actual_cut {m e : ℕ} {P : Finset ℕ} (pr : ∀ p ∈ P,p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+257^e)* ∏p∈P,(p+1)=2^(m+1)*257^e* ∏p∈P,p) :
    let S := P.filter fun p=> p≤T
    let U := S.filter fun p=> ∀ q∈S,¬p∣q+1
    (∏ p∈P,mass p) ≤ (∏ p∈S,mass p)*(B T)^U.card*((1048576:ℚ)/1048564) := by
  classical
  let S := P.filter fun p=>p≤T
  let U := S.filter fun p=>∀ q∈S,¬p∣q+1
  let A := P.filter fun p=>¬p≤T
  change _ ≤ (∏ p∈S,mass p)*(B T)^U.card*_
  have hz : Nat.Prime 257 := by norm_num
  have hk : ∀ q : ℕ,q.Prime → q∣257^e → q∈({257}:Finset ℕ) :=
    fun q hq hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨inside,_,unique,_,_,_,_,_⟩ := facts pr hk E
  obtain ⟨g,hg⟩ := exists_child ({257}:Finset ℕ)
  have full (p) (hp:p∈A) : p∈P := (mem_filter.mp hp).1
  have large (p) (hp:p∈A) : T<p := by have := (mem_filter.mp hp).2; omega
  have child (p) (hp:p∈A) (hn:g p≠1) : g p∈P :=
    let h := (hg p).2.2.1 hn
    inside _ h.1 h.2.1 h.2.2 p (full p hp) (hg p).1
  have neq (p) (hp:g p∈A) : g p≠1 := (pr _ (full _ hp)).1.ne_one
  have dbl (p) (hp:p∈A) (h:g p∈A) : 2*g p≤p+1 :=
    let hc := (hg p).2.2.1 (neq _ h)
    two_mul_le hc.1 hc.2.1 (pr p (full _ hp)).1 (pr p (full _ hp)).2 (hg p).1
  have inj (p) (hp:p∈A) (q) (hq:q∈A) (hn:g p≠1) (eq:g p=g q) : p=q :=
    let hc := (hg p).2.2.1 hn
    unique _ hc.1 hc.2.1 hc.2.2 _ (full _ hp) _ (full _ hq) (hg p).1 (eq ▸ (hg q).1)
  let V := A.filter fun p=>g p∉A
  let D := V.filter fun p=>g p≠1
  let L := V.filter fun p=>¬g p≠1
  have path : (∏p∈A,mass p) ≤ ∏p∈V,B p :=
    path_bound g B A.card A rfl (fun p hp => (pr _ (full _ hp)).1.pos)
      (fun p hp h => by have := dbl _ hp h; have := (pr _ (full _ h)).1.two_le; omega)
      (fun p hp q hq h eq => inj _ hp _ hq (neq _ h) eq)
      (fun p hp => one_add_le_B (pr _ (full _ hp)).1.two_le)
      (fun p hp h => B_step (pr _ (full _ h)).1.two_le (dbl _ hp h))
  have maps (p) (hp:p∈D) : g p∈U := by
    obtain ⟨hv,hn⟩ := mem_filter.mp hp
    obtain ⟨ha,hout⟩ := mem_filter.mp hv
    have hP := child _ ha hn
    have leT : g p≤T := by
      by_contra hl
      exact hout (mem_filter.mpr ⟨hP,hl⟩)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hP,leT⟩,?_⟩
    intro q hq hd
    have hc := (hg p).2.2.1 hn
    have eq := unique _ hc.1 hc.2.1 hc.2.2 _ (full _ ha) _ (mem_filter.mp hq).1 (hg p).1 hd
    have := (mem_filter.mp hq).2
    have := large _ ha
    omega
  have size : D.card ≤ U.card := card_le_card_of_injOn g maps (fun p hp q hq eq =>
    inj _ (mem_filter.mp (mem_filter.mp hp).1).1 _ (mem_filter.mp (mem_filter.mp hq).1).1 (mem_filter.mp hp).2 eq)
  have dcap : (∏p∈D,B p) ≤ (B T)^U.card := by
    calc
      _ ≤ ∏ _p∈D,B T := prod_le_prod (fun p hp => B_nonneg (pr _ (full _
        (mem_filter.mp (mem_filter.mp hp).1).1)).1.one_lt.le)
        (fun p hp => B_anti (by decide : 2≤T) (large _ (mem_filter.mp (mem_filter.mp hp).1).1).le)
      _ = _ := prod_const _
      _ ≤ _ := pow_le_pow_right₀ (by norm_num [B,T]) size
  have lcap : (∏p∈L,B p) ≤ (1048576:ℚ)/1048564 := by
    apply smooth_large (fun p hp => large _ (mem_filter.mp (mem_filter.mp hp).1).1)
    intro p hp
    have ha := (mem_filter.mp (mem_filter.mp hp).1).1
    have hn : g p=1 := by simpa using (mem_filter.mp hp).2
    obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=p+1) (z:=257) (by omega)
      (fun c hc ho hd => mem_singleton.mp ((hg p).2.1 hn c hc ho hd))
    refine ⟨k,j,?_,h⟩
    by_contra! hk0
    have hk0 : k=0 := by omega
    rw [hk0,pow_zero,one_mul] at h
    obtain ⟨q,hq⟩ := (pr p (full p ha)).1.odd_of_ne_two (pr p (full p ha)).2
    obtain ⟨r,hr⟩ := Odd.pow (by decide : Odd 257) (n:=j)
    omega
  have pcap : (∏p∈A,mass p)≤(B T)^U.card*((1048576:ℚ)/1048564) := by
    apply path.trans
    rw [←prod_filter_mul_prod_filter_not V (fun p=>g p≠1)]
    exact mul_le_mul dcap lcap (prod_nonneg fun p hp => B_nonneg
      (pr _ (full _ (mem_filter.mp (mem_filter.mp hp).1).1)).1.one_lt.le) (pow_nonneg (by norm_num [B,T]) _)
  rw [←prod_filter_mul_prod_filter_not P (fun p=>p≤T), mul_assoc]
  exact mul_le_mul_of_nonneg_left pcap (prod_nonneg fun p _ => by positivity)

end Whole257CutTail
#print axioms Whole257CutTail.actual_cut

namespace Whole257CutTail
open Finset
def candidates : Finset ℕ := {3,5,7,19,31,223,607,8191,16381,16447,19423,37633,63487,
  131071,155383,253951,262111,263167,507901,524221,524287,528391,602143,1019713,1048447,1048573}

theorem balance_q {m K K' : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem mass_window {m e : ℕ} {P : Finset ℕ} (pr : ∀ p ∈ P,p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+257^e)* ∏p∈P,(p+1)=2^(m+1)*257^e* ∏p∈P,p)
    (hm : 24 ≤ m) (he : 32 ≤ e) :
    (1999999:ℚ)/1000000 ≤ (∏p∈P,mass p) ∧ (∏p∈P,mass p)<2 := by
  have eq := balance_q pr (show 0<257^e by positivity) E
  push_cast at eq
  have sec : (1+(257:ℚ)^e)/257^e = 1+1/257^e := by field_simp <;> ring
  rw [sec] at eq
  change (1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e)*(∏p∈P,mass p)=2 at eq
  have cap (z:ℚ) (n k:ℕ) (hz:1≤z) (le:k≤n) : 1+1/z^n≤1+1/z^k :=
    add_le_add le_rfl (one_div_le_one_div_of_le (pow_pos (lt_of_lt_of_le zero_lt_one hz) _) (pow_le_pow_right₀ hz le))
  have cm := cap 2 m 24 (by norm_num) hm
  have ce := cap 257 e 32 (by norm_num) he
  have upper := mul_le_mul cm ce (by positivity) (by norm_num)
  have positive : 0<(∏p∈P,mass p) := prod_pos fun p _ => by unfold mass; positivity
  have lower : 1<(1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e) := by
    have h1 : (0:ℚ)<1/2^m := by positivity
    have h2 : (0:ℚ)<1/257^e := by positivity
    nlinarith [mul_pos h1 h2]
  constructor
  · have h := mul_le_mul_of_nonneg_right upper positive.le
    rw [eq] at h
    norm_num at h
    linarith
  · have h := mul_lt_mul_of_pos_right lower positive
    rw [one_mul,eq] at h
    exact h

end Whole257CutTail
namespace Whole257CandidateProducts
open Finset

def smallProducts : List ℕ → List ℕ
  | [] => [1]
  | q::qs =>
    let rest := smallProducts qs
    rest ++ (rest.map (q*·)).filter (· ≤ 524288)

theorem includes (L : List ℕ) (S : Finset ℕ) (hs : ∀ x∈S,x∈L)
    (positive : ∀ x∈S,0<x) (cap : ∏x∈S,x ≤ 524288) :
    (∏x∈S,x) ∈ smallProducts L := by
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
      have bnd : (∏x∈A,x) ≤ 524288 := (Nat.le_mul_of_pos_left _ (positive q hq)).trans (eq ▸ cap)
      have mem := ih A rest (fun x hx => positive x (mem_of_mem_erase hx)) bnd
      simp only [smallProducts,List.mem_append,List.mem_filter,List.mem_map,decide_eq_true_eq]
      exact Or.inr ⟨⟨_,mem,eq⟩,cap⟩
    · apply List.mem_append_left
      exact ih S (fun x hx => (List.mem_cons.mp (hs x hx)).resolve_left (fun h=>hq (h ▸ hx))) positive cap

end Whole257CandidateProducts
namespace Support1783
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open Finset Whole257CutTail
open Whole257CandidateProducts (smallProducts includes)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)

structure Data where
  kept : List ℕ
  absent : List ℕ
  owned : List ℕ
  products : List ℕ
  divisors : List ℕ

def basis (r : Data) := r.kept.filter (fun q => !r.owned.contains q)

def checked (r : Data) (d k j : ℕ) : Bool :=
  let v := 2^(k+1)*257^j*d-1
  decide (1048576<v) || r.kept.contains v || r.absent.contains v || decide (v≤1) ||
    r.divisors.any (fun q=>decide (1<q ∧ q<v ∧ q∣v))

def certified (r : Data) : Bool :=
  (smallProducts (basis r)).all (fun x=>r.products.contains x) &&
  r.products.all (fun d=>(List.range 20).all (fun k=>(List.range 3).all (checked r d k)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem finite_census (r : Data) (cert : certified r = true) {S : Finset ℕ} (hs : ∀ x∈S,x∈basis r) (pos : ∀ x∈S,0<x)
    {b c p : ℕ} (hb : 1≤b) (hb' : b≤20) (hc : c≤2) (hp : p.Prime) (bound : p≤1048576)
    (eq : p+1=2^b*257^c*∏x∈S,x) : p∈r.kept ∨ p∈r.absent := by
  obtain ⟨coverage,table⟩ := Bool.and_eq_true_iff.mp cert
  have tab := List.all_eq_true.mp table
  have two : 2≤2^b := Nat.le_of_dvd (pow_pos (by decide) _) (dvd_pow_self 2 (by omega))
  have one : 0<257^c := by positivity
  have mult : 2 ≤ 2^b*257^c := (Nat.le_mul_of_pos_right _ one).trans' two
  have cap : ∏x∈S,x≤524288 := by
    have := Nat.mul_le_mul_right (∏x∈S,x) mult
    omega
  have memb : (∏x∈S,x)∈r.products := by
    simpa using (List.all_eq_true.mp coverage _ (includes (basis r) S hs pos cap))
  have val : 2^(b-1+1)*257^c*(∏x∈S,x)-1 = p := by rw [Nat.sub_add_cancel hb,←eq]; omega
  have check := List.all_eq_true.mp (List.all_eq_true.mp (tab _ memb) (b-1) (List.mem_range.mpr (by omega))) c (List.mem_range.mpr (by omega))
  simp only [checked, val, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem,List.any_eq_true] at check
  rcases check with (((v|good)|no)|v)|⟨q,_,v⟩
  · omega
  · exact Or.inl good
  · exact Or.inr no
  · have := hp.two_le; omega
  · exact False.elim (((Nat.dvd_prime hp).mp v.2.2).elim (by omega) (by omega))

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


private theorem forest_census (r : Data) (cert : certified r = true) {P : Finset ℕ} (pr : ∀ p∈P,p.Prime ∧ p≠2)
    (closed : ∀p∈P,∀q : ℕ, q.Prime→q≠2→q≠257→q∣p+1→q∈P)
    (squarefree : ∀p∈P,∀q : ℕ, q.Prime→q≠2→q≠257→¬q*q∣p+1)
    (smaller : ∀p∈P,∀q : ℕ, q.Prime→q≠2→q∣p+1→q<p)
    (owned : ∀p∈P,p∉r.kept→∀q∈r.owned,¬q∣p+1)
    (away : ∀p∈P,p∉r.absent) :
    ∀p∈P,p≤1048576→p∈r.kept := by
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
    have bmax : b≤20 := by
      by_contra! low
      have h := Nat.pow_le_pow_right (by decide : 0<2) low
      norm_num at h
      omega
    have cmax : c≤2 := by
      by_contra! low
      have h := Nat.pow_le_pow_right (by decide : 0<257) low
      norm_num at h
      omega
    exact (finite_census r cert inbasis (fun x hx=>(props _ hx).1.pos) bpos bmax cmax
      (pr _ hp).1 bound exact_shift).elim bad (away _ hp)

private theorem close (r : Data) (cert : certified r = true)
    (num : (∏p∈r.kept.toFinset,mass p)*(B T)^r.kept.toFinset.card*((1048576:ℚ)/1048564) < 1999999/1000000)
    {m e : ℕ} {P : Finset ℕ} (pr : ∀ p∈P,p.Prime ∧ p≠2)
    (E : (2^m+1)*(1+257^e)*∏p∈P,(p+1)=2^(m+1)*257^e*∏p∈P,p)
    (hm : 24 ≤ m) (he : 32 ≤ e)
    (owned : ∀p∈P,p∉r.kept→∀q∈r.owned,¬q∣p+1) (away : ∀p∈P,p∉r.absent) : False := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hk : ∀ q : ℕ,q.Prime→q∣257^e→ q∈({257}:Finset ℕ) :=
    fun q hq hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨closed,_,_,_,_,sq,_,_⟩ := facts pr hk E
  have small := forest_census r cert pr
    (fun p hp q hq h2 hz hd=>closed q hq h2 (by simpa using hz) p hp hd)
    (fun p hp q hq h2 hz hd=>sq q hq h2 (by simpa using hz) p hp hd)
    (fun p hp q hq h2 hd=>by
      have d:=two_mul_le hq h2 (pr p hp).1 (pr p hp).2 hd
      have := hq.two_le
      omega) owned away
  let S := P.filter fun p=>p≤T
  let U := S.filter fun p=>∀ q∈S,¬p∣q+1
  have sub : S⊆r.kept.toFinset := fun p hp=> List.mem_toFinset.mpr (small p (mem_filter.mp hp).1 (mem_filter.mp hp).2)
  have h := actual_cut pr E
  change (∏ p∈P,mass p) ≤ (∏ p∈S,mass p)*(B T)^U.card*((1048576:ℚ)/1048564) at h
  have sm : (∏ p∈S,mass p) ≤ ∏ p∈r.kept.toFinset,mass p :=
    prod_le_prod_of_subset_of_one_le sub (fun p _ => by unfold mass; positivity)
      (fun p _ _ => by exact le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/(p:ℚ)))
  have card : U.card ≤ r.kept.toFinset.card := card_le_card ((filter_subset _ _).trans sub)
  have pw := pow_le_pow_right₀ (by norm_num [T,B] : 1≤B T) card
  have cap := mul_le_mul sm pw (by positivity) (prod_nonneg fun p _ => by unfold mass; positivity)
  exact (not_lt_of_ge (mass_window pr E hm he).1) ((h.trans
    (mul_le_mul_of_nonneg_right cap (by norm_num))).trans_lt num)

def required : Finset ℕ := {3,5,7,19,31,223,1783}
def forbidden : Finset ℕ := {13,37,61,127,151,257,607}
def missingFirst : Data := ⟨[3, 5, 7, 19, 31, 223, 1783, 3967, 4111, 7933, 8191, 8221, 16381, 16447, 19531, 32887, 63463, 63487, 75391, 126943, 131071, 156217, 228223, 253951, 262111, 263071, 263167, 312397, 507901, 524221, 524287, 528391, 602983, 622477, 1015423, 1019713, 1048447, 1048573],[13, 37, 61, 127, 151, 257, 607, 991],[3, 5, 7, 223],[1, 19, 31, 589, 1783, 3967, 4111, 7933, 8191, 8221, 16381, 16447, 19531, 32887, 33877, 55273, 63463, 63487, 75373, 75391, 78109, 122977, 126943, 127441, 131071, 150727, 155629, 156199, 156217, 228223, 245923, 253921, 253951, 254851, 262111, 263071, 263167, 311239, 312397, 312493, 371089, 507811, 507901, 509857, 524221, 524287],[3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 53, 59, 71, 107, 131, 167, 181, 211, 317, 419, 487, 509, 683]⟩
private theorem missingFirst_cert : certified missingFirst = true := by decide +kernel
private theorem missingFirst_num : (∏p∈missingFirst.kept.toFinset,mass p)*(B T)^missingFirst.kept.toFinset.card*((1048576:ℚ)/1048564) < 1999999/1000000 := by decide +kernel
private theorem missingFirst_false {a e : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (ha : 24≤a) (he : 32≤e) (req : required⊆P) (ban : ∀q∈forbidden,q∉P)
     (no991 : 991∉P) : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hk : ∀ q : ℕ,q.Prime→q∣257^e→ q∈({257}:Finset ℕ) :=
    fun q hq hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts pr hk E
  apply close missingFirst missingFirst_cert missingFirst_num pr E ha he
  · intro p hp bad q hq hd
    change q∈([3, 5, 7, 223]:List ℕ) at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · have eq := unique 3 (by norm_num) (by decide) (by decide) _ hp 5 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 5∈missingFirst.kept))
    · have eq := unique 5 (by norm_num) (by decide) (by decide) _ hp 19 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 19∈missingFirst.kept))
    · have eq := unique 7 (by norm_num) (by decide) (by decide) _ hp 223 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 223∈missingFirst.kept))
    · have eq := unique 223 (by norm_num) (by decide) (by decide) _ hp 1783 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 1783∈missingFirst.kept))
  · intro p hp hmem
    change p∈([13, 37, 61, 127, 151, 257, 607, 991]:List ℕ) at hmem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ban 13 (by decide) hp
    · exact ban 37 (by decide) hp
    · exact ban 61 (by decide) hp
    · exact ban 127 (by decide) hp
    · exact ban 151 (by decide) hp
    · exact ban 257 (by decide) hp
    · exact ban 607 (by decide) hp
    · exact no991 hp
def withDonor : Data := ⟨[3, 5, 7, 19, 31, 223, 991, 1783, 7927, 8191, 16381, 16447, 19531, 131071, 228223, 262111, 263167, 524221, 524287, 528391, 622477, 1048447, 1048573],[13, 37, 61, 127, 151, 257, 607, 4111],[3, 5, 7, 31, 223, 991],[1, 19, 1783, 7927, 8191, 16381, 16447, 19531, 33877, 131071, 150613, 155629, 228223, 262111, 263167, 311239, 312493, 371089, 524221, 524287],[3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 47, 71, 83, 107, 167, 181, 317]⟩
private theorem withDonor_cert : certified withDonor = true := by decide +kernel
private theorem withDonor_num : (∏p∈withDonor.kept.toFinset,mass p)*(B T)^withDonor.kept.toFinset.card*((1048576:ℚ)/1048564) < 1999999/1000000 := by decide +kernel
private theorem withDonor_false {a e : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (ha : 24≤a) (he : 32≤e) (req : required⊆P) (ban : ∀q∈forbidden,q∉P)
    (yes991 : 991∈P) (yes7927 : 7927∈P) (no4111 : 4111∉P) : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hk : ∀ q : ℕ,q.Prime→q∣257^e→ q∈({257}:Finset ℕ) :=
    fun q hq hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts pr hk E
  apply close withDonor withDonor_cert withDonor_num pr E ha he
  · intro p hp bad q hq hd
    change q∈([3, 5, 7, 31, 223, 991]:List ℕ) at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · have eq := unique 3 (by norm_num) (by decide) (by decide) _ hp 5 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 5∈withDonor.kept))
    · have eq := unique 5 (by norm_num) (by decide) (by decide) _ hp 19 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 19∈withDonor.kept))
    · have eq := unique 7 (by norm_num) (by decide) (by decide) _ hp 223 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 223∈withDonor.kept))
    · have eq := unique 31 (by norm_num) (by decide) (by decide) _ hp 991 yes991 hd (by decide)
      exact bad (eq ▸ (by decide : 991∈withDonor.kept))
    · have eq := unique 223 (by norm_num) (by decide) (by decide) _ hp 1783 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 1783∈withDonor.kept))
    · have eq := unique 991 (by norm_num) (by decide) (by decide) _ hp 7927 yes7927 hd (by decide)
      exact bad (eq ▸ (by decide : 7927∈withDonor.kept))
  · intro p hp hmem
    change p∈([13, 37, 61, 127, 151, 257, 607, 4111]:List ℕ) at hmem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ban 13 (by decide) hp
    · exact ban 37 (by decide) hp
    · exact ban 61 (by decide) hp
    · exact ban 127 (by decide) hp
    · exact ban 151 (by decide) hp
    · exact ban 257 (by decide) hp
    · exact ban 607 (by decide) hp
    · exact no4111 hp
def withoutDonor : Data := ⟨[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 16381, 16447, 19531, 37657, 131071, 228223, 262111, 263167, 524221, 524287, 528391, 622477, 1048447, 1048573],[13, 37, 61, 127, 151, 257, 607, 4111, 7927],[3, 5, 7, 31, 223],[1, 19, 991, 1783, 8191, 16381, 16447, 18829, 19531, 33877, 37657, 131071, 155629, 228223, 262111, 263167, 311239, 312493, 371089, 524221, 524287],[3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 47, 67, 71, 107, 167, 181, 317, 461]⟩
private theorem withoutDonor_cert : certified withoutDonor = true := by decide +kernel
private theorem withoutDonor_num : (∏p∈withoutDonor.kept.toFinset,mass p)*(B T)^withoutDonor.kept.toFinset.card*((1048576:ℚ)/1048564) < 1999999/1000000 := by decide +kernel
private theorem withoutDonor_false {a e : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (ha : 24≤a) (he : 32≤e) (req : required⊆P) (ban : ∀q∈forbidden,q∉P)
    (yes991 : 991∈P) (no4111 : 4111∉P) (no7927 : 7927∉P) : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hk : ∀ q : ℕ,q.Prime→q∣257^e→ q∈({257}:Finset ℕ) :=
    fun q hq hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts pr hk E
  apply close withoutDonor withoutDonor_cert withoutDonor_num pr E ha he
  · intro p hp bad q hq hd
    change q∈([3, 5, 7, 31, 223]:List ℕ) at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · have eq := unique 3 (by norm_num) (by decide) (by decide) _ hp 5 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 5∈withoutDonor.kept))
    · have eq := unique 5 (by norm_num) (by decide) (by decide) _ hp 19 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 19∈withoutDonor.kept))
    · have eq := unique 7 (by norm_num) (by decide) (by decide) _ hp 223 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 223∈withoutDonor.kept))
    · have eq := unique 31 (by norm_num) (by decide) (by decide) _ hp 991 yes991 hd (by decide)
      exact bad (eq ▸ (by decide : 991∈withoutDonor.kept))
    · have eq := unique 223 (by norm_num) (by decide) (by decide) _ hp 1783 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 1783∈withoutDonor.kept))
  · intro p hp hmem
    change p∈([13, 37, 61, 127, 151, 257, 607, 4111, 7927]:List ℕ) at hmem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ban 13 (by decide) hp
    · exact ban 37 (by decide) hp
    · exact ban 61 (by decide) hp
    · exact ban 127 (by decide) hp
    · exact ban 151 (by decide) hp
    · exact ban 257 (by decide) hp
    · exact ban 607 (by decide) hp
    · exact no4111 hp
    · exact no7927 hp
theorem forced {a e : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (ha : 24≤a) (he : 32≤e) (req : required⊆P) (ban : ∀q∈forbidden,q∉P) :
    991∈P ∧ 4111∈P := by
  classical
  have h991 : 991∈P := by
    by_contra hn
    exact missingFirst_false pr E ha he req ban hn
  refine ⟨h991,?_⟩
  by_contra hn
  by_cases h7927 : 7927∈P
  · exact withDonor_false pr E ha he req ban h991 h7927 hn
  · exact withoutDonor_false pr E ha he req ban h991 hn h7927
#print axioms forced
end Support1783
