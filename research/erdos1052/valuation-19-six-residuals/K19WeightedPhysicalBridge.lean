import JointClosedCut
import K19RemainingBudget
import K19WeightedTerminal
import RootCardHit
import K19OwnerFloor
import K19LeastChild
import PrimeRay1783Escape
import K19Mixed
import JointListEulerLink
import K19PrimeActualCut
import K19MixedSound
import K19ShallowGeneral
import K19Physical
import K19SmoothRoster80

/-! Weighted physical Euler cuts for the valuation-19 1783 arm. -/

/- Charge the boundary anchors of a prime forest to their disjoint sets
of eligible small children. The largest-child path stays above the cutoff
until every ordinary child of the current vertex is small. -/
namespace K19WeightedForest
open Finset JointClosedCut OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def children (P : Finset ℕ) (p : ℕ) := P.filter (·∣p+1)
def eligible (S : Finset ℕ) := S.filter fun q=>∀r∈S,¬q∣r+1

theorem weighted_cut {P : Finset ℕ} {T : ℕ} {cap : ℚ} (w : ℕ→ℚ)
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (inside : ∀q:ℕ,q.Prime → q≠2 → q≠257 → ∀p∈P,q∣p+1→q∈P)
    (unique : ∀q∈P,∀p∈P,∀r∈P,q∣p+1→q∣r+1→p=r)
    (smooth : ∀{L : Finset ℕ}, (∀p∈L,p.Prime) → (∀p∈L,T<p) →
      (∀p∈L,∃k j:ℕ,1≤k ∧ p+1=2^k*257^j) → (∏p∈L,B p)≤cap)
    (unit : ∀q∈P,1≤w q)
    (anchor : ∀p∈P,T<p → (children P p).Nonempty →
      (children P p⊆eligible (P.filter (·≤T))) → B p≤∏q∈children P p,w q) :
    let S := P.filter (·≤T)
    (∏p∈P,mass p)≤(∏p∈S,mass p)*(∏q∈eligible S,w q)*cap := by
  classical
  let S := P.filter (·≤T)
  let A := P.filter fun p=>¬p≤T
  let ch := children P
  let g (p : ℕ) := if h : (ch p).Nonempty then (ch p).max' h else 1
  let V := A.filter fun p=>g p∉A
  let D := V.filter fun p=>(ch p).Nonempty
  let L := V.filter fun p=>¬(ch p).Nonempty
  have child (p q) (hq:q∈ch p) : q∈P ∧ q∣p+1 := mem_filter.mp hq
  have hg (p) (h:(ch p).Nonempty) : g p∈ch p := by
    simpa [g,h] using (ch p).max'_mem h
  have ne (p) (h:g p∈A) : (ch p).Nonempty := by
    by_contra no
    have eq : g p=1 := by simp [g,no]
    exact (pr _ (mem_filter.mp h).1).1.ne_one eq
  have path : (∏p∈A,mass p)≤∏p∈V,B p := by
    apply path_bound g B A.card A rfl (fun p hp=>(pr _ (mem_filter.mp hp).1).1.pos)
    · intro p hp h
      have q := child _ _ (hg p (ne p h))
      have db := two_mul_le (pr _ q.1).1 (pr _ q.1).2.1 (pr _ (mem_filter.mp hp).1).1
        (pr _ (mem_filter.mp hp).1).2.1 q.2
      have := (pr _ q.1).1.two_le
      omega
    · intro p hp q hq hh eq
      have h1 := child _ _ (hg p (ne p hh))
      have h2 := child _ _ (hg q (ne q (eq ▸ hh)))
      exact unique _ h1.1 _ (mem_filter.mp hp).1 _ (mem_filter.mp hq).1 h1.2 (eq ▸ h2.2)
    · exact fun p hp=>one_add_le_B (pr _ (mem_filter.mp hp).1).1.two_le
    · intro p hp h
      have q := child _ _ (hg p (ne p h))
      exact B_step (pr _ q.1).1.two_le (two_mul_le (pr _ q.1).1 (pr _ q.1).2.1
        (pr _ (mem_filter.mp hp).1).1 (pr _ (mem_filter.mp hp).1).2.1 q.2)
  have within (p) (hp:p∈D) : ch p⊆eligible S := by
    obtain ⟨hv,h⟩ := mem_filter.mp hp
    obtain ⟨ha,out⟩ := mem_filter.mp hv
    have gp := child _ _ (hg p h)
    have small : g p≤T := by
      by_contra no
      exact out (mem_filter.mpr ⟨gp.1,no⟩)
    intro q hq
    obtain ⟨mem,dv⟩ := child _ _ hq
    have bound : q≤g p := by simpa [g,h] using (ch p).le_max' q hq
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem,bound.trans small⟩,?_⟩
    intro r hr rd
    have same := unique q mem p (mem_filter.mp ha).1 r (mem_filter.mp hr).1 dv rd
    exact (mem_filter.mp ha).2 (same ▸ (mem_filter.mp hr).2)
  have pd (p) (h:p∈D) := (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have disj : (D : Set ℕ).PairwiseDisjoint ch := by
    intro p hp r hr different
    exact disjoint_left.mpr fun q hq hq' => different (unique q (child _ _ hq).1 p (pd p hp) r
      (pd r hr) (child _ _ hq).2 (child _ _ hq').2)
  have incl : D.biUnion ch⊆eligible S := by
    intro q h
    obtain ⟨p,hp,hq⟩ := mem_biUnion.mp h
    exact within p hp hq
  have up (q) (hq:q∈eligible S) := unit q (mem_filter.mp (mem_filter.mp hq).1).1
  have multi : (∏p∈D,B p)≤∏q∈eligible S,w q := calc
    _ ≤ ∏p∈D,∏q∈ch p,w q := prod_le_prod (fun p hp=>B_nonneg (pr p (pd p hp)).1.one_lt.le)
      (fun p hp=>anchor _ (pd p hp) (Nat.lt_of_not_ge (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2)
        (mem_filter.mp hp).2 (within p hp))
    _ = _ := (prod_biUnion disj).symm
    _ ≤ _ := prod_le_prod_of_subset_of_one_le incl (fun q h=>zero_le_one.trans (up q (incl h)))
      (fun q h _=>up q h)
  have pl (p) (hp:p∈L) := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have leaves : (∏p∈L,B p)≤cap := by
    apply smooth (fun p h=>(pr p (pl p h)).1)
      (fun p h=>Nat.lt_of_not_ge (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2)
    intro p hp
    obtain ⟨k,j,eq⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=p+1) (z:=257) (by omega) (by
      intro q pq odd dv
      by_contra different
      exact (mem_filter.mp hp).2 ⟨q,mem_filter.mpr ⟨inside q pq odd different p (pl p hp) dv,dv⟩⟩)
    refine ⟨k,j,?_,eq⟩
    by_contra! hk
    have z : k=0 := by omega
    rw [z,pow_zero,one_mul] at eq
    obtain ⟨q,hq⟩ := (pr p (pl p hp)).1.odd_of_ne_two (pr p (pl p hp)).2.1
    obtain ⟨r,hr⟩ := Odd.pow (by decide : Odd 257) (n:=j)
    omega
  have tail : (∏p∈A,mass p)≤(∏q∈eligible S,w q)*cap := by
    apply path.trans
    rw [←prod_filter_mul_prod_filter_not V (fun p=>(ch p).Nonempty)]
    exact mul_le_mul multi leaves (prod_nonneg fun p hp=>B_nonneg (pr p (pl p hp)).1.one_lt.le)
      (prod_nonneg fun q h=>zero_le_one.trans (up q h))
  change _≤(∏p∈S,mass p)*(∏q∈eligible S,w q)*cap
  rw [←prod_filter_mul_prod_filter_not P (·≤T),mul_assoc]
  exact mul_le_mul_of_nonneg_left tail (prod_nonneg fun _ _=>by dsimp [mass]; positivity)
#print axioms weighted_cut
end K19WeightedForest

/- Translate the conservative integer weighted terminal into a strict
contradiction for the actual rational Euler product. -/
namespace K19WeightedRational
open Finset JointListKernel JointClosedCut
open private JointListArithmetic.pair_spec from JointListArithmetic
open private JointListKernel.list_euler_bound from RootCardHit

def factor (S a : ℕ) : ℚ := ((S+a:ℕ):ℚ)/S

theorem factor_prod (S : ℕ) (xs : List ℕ) :
    (xs.map (factor S)).prod = (((xs.map (fun a=>S+a)).prod : ℕ):ℚ)/(S:ℚ)^xs.length := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_mul,ih,factor,
      div_mul_div_comm,pow_succ]
    congr 1
    exact mul_comm _ _

theorem list_cap (S : ℕ) (xs : List ℕ) (small : xs.sum<S) :
    (xs.map (factor S)).prod ≤ (S:ℚ)/((S-xs.sum:ℕ):ℚ) := by
  have sp : (0:ℚ)<S := by exact_mod_cast (show 0<S by omega)
  have rem : (0:ℚ)<((S-xs.sum:ℕ):ℚ) := by exact_mod_cast (Nat.sub_pos_of_lt small)
  rw [factor_prod,div_le_div_iff₀ (pow_pos sp _) rem]
  have integer := K19RemainingBudget.remaining S xs small.le
  rw [pow_succ,Nat.mul_comm (S^xs.length) S] at integer
  exact_mod_cast integer

theorem list_dominates (f : ℕ→ℚ) (unit : ∀q,1≤f q) (xs : List ℕ) :
    (∏q∈xs.toFinset,f q)≤(xs.map f).prod := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    simp only [List.toFinset_cons,List.map_cons,List.prod_cons]
    have pos : 0≤(xs.map f).prod := List.prod_nonneg (by
      intro x hx
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
      exact zero_le_one.trans (unit p))
    by_cases mem : q∈xs.toFinset
    · rw [insert_eq_of_mem mem]
      exact ih.trans (le_mul_of_one_le_left pos (unit q))
    · rw [prod_insert mem]
      exact mul_le_mul_of_nonneg_left ih (zero_le_one.trans (unit q))

theorem impossible (weight : ℕ→ℕ) (I : Input) (h : ℕ) (K : List ℕ) (U : List Label)
    (den : 0<I.capD) (realMass : ℚ) (near : (h:ℚ)/windowscale<realMass)
    (cap : realMass ≤ (∏q∈(U.map Label.value).toFinset,mass q) *
      (∏q∈(K19WeightedTerminal.available K U).toFinset,factor scale (weight q))*((I.capN:ℚ)/I.capD)) :
    K19WeightedTerminal.hit weight I h K U=false := by
  by_contra hfail
  have hit : K19WeightedTerminal.hit weight I h K U=true := by simpa using hfail
  let Q := U.map Label.value
  let A := K19WeightedTerminal.available K U
  let B := (A.map weight).sum
  have budget : B<scale := K19WeightedTerminal.positive_budget hit
  obtain ⟨_,arith⟩ := of_decide_eq_true hit
  change (productPair Q).1*I.capN*scale*windowscale ≤ h*(productPair Q).2*I.capD*(scale-B) at arith
  have sc : (0:ℚ)<scale := by norm_num [scale]
  have ds : (0:ℚ)<((scale-B:ℕ):ℚ) := by exact_mod_cast (Nat.sub_pos_of_lt budget)
  have ws : (0:ℚ)<windowscale := by norm_num [windowscale]
  have cd : (0:ℚ)<I.capD := by exact_mod_cast den
  have unit (p : ℕ) : 1≤factor scale (weight p) := by
    unfold factor
    rw [le_div_iff₀ sc,Nat.cast_add,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  have tail : (∏q∈A.toFinset,factor scale (weight q)) ≤ (scale:ℚ)/((scale-B:ℕ):ℚ) := by
    apply (list_dominates _ unit A).trans
    simpa only [List.map_map,Function.comp_def] using list_cap scale (A.map weight) budget
  rcases eq : productPair Q with ⟨n,d⟩
  have pair := JointListArithmetic.pair_spec Q
  rw [eq] at pair arith
  dsimp only at pair arith
  have dp : (0:ℚ)<d := by exact_mod_cast pair.1
  have left := (JointListKernel.list_euler_bound Q).trans
    ((eq_div_iff dp.ne').mpr pair.2.symm).le
  have upper : (h:ℚ)/windowscale < ((n:ℚ)/d)*((scale:ℚ)/((scale-B:ℕ):ℚ))*((I.capN:ℚ)/I.capD) :=
    (near.trans_le cap).trans_le (mul_le_mul_of_nonneg_right (mul_le_mul left tail
      (prod_nonneg fun q _ => zero_le_one.trans (unit q)) (by positivity)) (by positivity))
  have compare : (h:ℚ)*d*I.capD*((scale-B:ℕ):ℚ)<(n:ℚ)*I.capN*scale*windowscale := by
    field_simp at upper
    linarith only [upper]
  exact (not_lt_of_ge arith) (by exact_mod_cast compare)
#print axioms impossible
end K19WeightedRational

/- Transport the disjoint-root estimate to a list search state on one
closed side of the ordinary prime support in the original balance. -/
namespace K19WeightedKnown
open Finset JointClosedCut K19WeightedForest JointListKernel
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem terminal {P F : Finset ℕ} {a e : ℕ} (I : Input) (weight : ℕ→ℕ)
    (h : ℕ) (K : List ℕ) (U : List Label) (den : 0<I.capD)
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (sub : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (smooth : ∀{L : Finset ℕ}, (∀p∈L,p.Prime) → (∀p∈L,I.cutoff<p) →
      (∀p∈L,∃k j:ℕ,1≤k ∧ p+1=2^k*257^j) → (∏p∈L,B p)≤(I.capN:ℚ)/I.capD)
    (charge : ∀p∈F,I.cutoff<p → (children F p).Nonempty →
      children F p⊆eligible (F.filter (·≤I.cutoff)) →
      B p≤∏q∈children F p,K19WeightedRational.factor scale (weight q))
    (must : ∀q∈K,q∈F.filter (·≤I.cutoff))
    (possible : ∀q∈F.filter (·≤I.cutoff),∃l∈U,l.value=q)
    (near : (h:ℚ)/windowscale<∏p∈F,mass p) : K19WeightedTerminal.hit weight I h K U=false := by
  classical
  let S := F.filter (·≤I.cutoff)
  let w := fun q=>K19WeightedRational.factor scale (weight q)
  have unit (p) : 1≤w p := by
    change 1≤((scale+weight p:ℕ):ℚ)/(scale:ℚ)
    rw [le_div_iff₀ (show (0:ℚ)<scale by norm_num [scale]),Nat.cast_add,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  have hk : ∀q:ℕ,q.Prime → q∣257^e → q∈({257}:Finset ℕ) :=
    fun q pq dv=>mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq (by norm_num)).mp (pq.dvd_of_dvd_pow dv))
  obtain ⟨supply,_,one,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts
    (fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩) hk balance
  have total := weighted_cut w (fun p hp=>pr p (sub hp))
    (fun q pq q2 qz p hp dv=>closed p hp q (supply q pq q2 (by simpa using qz) p (sub hp) dv) dv)
    (fun q hq p hp r hr=>one q (pr q (sub hq)).1 (pr q (sub hq)).2.1
      (by simpa using (pr q (sub hq)).2.2) p (sub hp) r (sub hr))
    smooth (fun q _=>unit q) charge
  have incl : S⊆(U.map Label.value).toFinset := by
    intro q hq
    obtain ⟨l,mem,eq⟩ := possible q hq
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,mem,eq⟩)
  have roots : eligible S⊆(K19WeightedTerminal.available K U).toFinset := by
    intro q hq
    obtain ⟨mem,free⟩ := mem_filter.mp hq
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp (incl mem),
      List.all_eq_true.mpr (fun p hp=>decide_eq_true (free p (must p hp)))⟩)
  have first : (∏q∈S,mass q)≤∏q∈(U.map Label.value).toFinset,mass q :=
    prod_le_prod_of_subset_of_one_le incl (fun _ _=>by dsimp [mass]; positivity)
      (fun _ _ _=>le_add_of_nonneg_right (by positivity))
  have last : (∏q∈eligible S,w q)≤∏q∈(K19WeightedTerminal.available K U).toFinset,w q :=
    prod_le_prod_of_subset_of_one_le roots (fun p _=>zero_le_one.trans (unit p)) (fun p _ _=>unit p)
  exact K19WeightedRational.impossible weight I h K U den _ near
    (total.trans (mul_le_mul_of_nonneg_right (mul_le_mul first last
      (prod_nonneg fun p _=>zero_le_one.trans (unit p)) (prod_nonneg fun _ _=>by dsimp [mass]; positivity))
      (by positivity)))
#print axioms terminal
end K19WeightedKnown

/- Each nonempty boundary anchor can charge its entire Euler envelope to
its least ordinary child using a verified singleton-or-merger floor. -/
namespace K19OwnerCharge
open Finset JointClosedCut K19WeightedForest K19OwnerFloor K19MergeWeightTable
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open JointListKernel

theorem factor_bound {T p q : ℕ} (hT : 2≤T) (rows : List Row)
    (checked : rows.all (good T)=true) (large : T<p) (prime : p.Prime)
    (form : (∃k j:ℕ,0<k ∧ p+1=2^k*257^j*q) ∨ 2*q*q≤p+1) :
    B p≤K19WeightedRational.factor scale (K19WeightedExamples.units T (pairs rows) q) := by
  obtain ⟨lt,le⟩ := realized rows checked large (PrimeRay1783Cut.noFactor_of_prime prime) form
  let L := lower T rows q
  have hl : 2≤L := by change 2≤lower T rows q; omega
  have sc : (0:ℚ)<scale := by norm_num [scale]
  have lp : (0:ℚ)<(L:ℚ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<L by omega))
  let u := K19WeightedExamples.units T (pairs rows) q
  have round : 2*scale≤u*(L-1) := rounding scale L hl
  have cost : (2:ℚ)*scale ≤ (u:ℚ)*((L:ℚ)-1) := by
    rw [←Nat.cast_one,←Nat.cast_sub (show 1≤L by omega)]
    exact_mod_cast round
  apply (B_anti hl le).trans
  change ((L:ℚ)+1)/((L:ℚ)-1)≤((scale+u:ℕ):ℚ)/scale
  rw [div_le_div_iff₀ lp sc,Nat.cast_add]
  nlinarith only [cost]

theorem anchor {P F : Finset ℕ} {a e T : ℕ} (ht : 2≤T) (rows : List Row)
    (checked : rows.all (good T)=true) (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (sub : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    {p : ℕ} (pf : p∈F) (large : T<p) (has : (children F p).Nonempty) :
    B p≤∏q∈children F p,K19WeightedRational.factor scale (K19WeightedExamples.units T (pairs rows) q) := by
  classical
  let C := children F p
  let q := C.min' has
  have mem : q∈C := C.min'_mem has
  obtain ⟨qf,dv⟩ := mem_filter.mp mem
  have hp := pr p (sub pf)
  have hq := pr q (sub qf)
  have hk : ∀r:ℕ,r.Prime → r∣257^e → r∈({257}:Finset ℕ) :=
    fun r hr hd=>mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨supply,_,_,_,_,sq,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts
    (fun r hr=>⟨(pr r hr).1,(pr r hr).2.1⟩) hk balance
  have form := K19LeastChild.shape hp.1 hp.2.1 hq.1 hq.2.1 dv
    (sq q hq.1 hq.2.1 (by simpa using hq.2.2) p (sub pf))
    (fun r hr r2 rz hd=>C.min'_le _ (mem_filter.mpr ⟨closed p pf r
      (supply r hr r2 (by simpa using rz) p (sub pf) hd) hd,hd⟩))
  let w := fun c=>K19WeightedRational.factor scale (K19WeightedExamples.units T (pairs rows) c)
  have unit (c) : 1≤w c := by
    unfold w K19WeightedRational.factor
    rw [le_div_iff₀ (show (0:ℚ)<scale by norm_num [scale]),Nat.cast_add,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  have hd : ({q}:Finset ℕ)⊆C := singleton_subset_iff.mpr mem
  have total := prod_le_prod_of_subset_of_one_le (f:=w) hd (fun c _=>zero_le_one.trans (unit c)) (fun c _ _=>unit c)
  exact (factor_bound ht rows checked large hp.1 form).trans (by simpa using total)
#print axioms anchor
end K19OwnerCharge

/- Both integer upper bounds apply to ordinary prime sides of a unitary-perfect balance. -/
namespace K19WeightedTerminal
open JointListKernel Finset
open private JointListKernel.ban_fits JointListKernel.choose_fits JointListKernel.absent_fits JointListKernel.cluster_fits from JointListSound
theorem rootVerify_false (weight : ℕ→ℕ) {I : Input} (W : Realization I) (rootSound : ∀s K U, (∀p∈K,p∈W.X s) → (∀p∈W.X s,∃l∈U,l.value=p) →
        hit weight I (I.low s) K U=false) (k : Trace) {x : State} (fit : Fits W x)
    (ok : K19WeightedTerminal.rootVerify weight I x k=true) : False := by
  induction k generalizing x with
  | collision s =>
    obtain ⟨p,hp,h⟩ := List.any_eq_true.mp ok
    obtain ⟨l,hl,eq⟩ := fit.may s p (fit.must s p hp)
    have y : (x.may s).any (fun v=>v.value==p)=true :=
      List.any_eq_true.mpr ⟨l,hl,by simp [eq]⟩
    simp [y] at h
  | tooLarge s =>
    have no := W.lower s (x.must s) (fit.nodup s) (fit.must s)
    exact Bool.false_ne_true (no.symm.trans ok)
  | tooSmall s =>
    simp only [K19WeightedTerminal.rootVerify,Bool.or_eq_true] at ok
    rcases ok with basic | sharp
    · exact W.upper s (x.may s) (fit.may s) (of_decide_eq_true basic)
    · exact Bool.false_ne_true ((rootSound s _ _ (fit.must s) (fit.may s)).symm.trans sharp)
  | excludeOne s v k ih =>
    simp only [K19WeightedTerminal.rootVerify,Bool.and_eq_true] at ok
    obtain ⟨big,rest⟩ := ok
    apply ih _ rest
    apply JointListKernel.ban_fits fit
    intro has
    apply Bool.false_ne_true
    symm
    refine big.symm.trans (W.lower s _ (fit.nodup s).insert ?_)
    intro p h
    rcases List.mem_insert_iff.mp h with rfl|hp
    · exact has
    · exact fit.must s p hp
  | split v a b c ia ib ic =>
    simp only [K19WeightedTerminal.rootVerify,Bool.and_eq_true] at ok
    obtain ⟨⟨ra,rb⟩,rc⟩ := ok
    by_cases h0 : v∈W.X false
    · exact ib (JointListKernel.choose_fits fit h0) rb
    by_cases h1 : v∈W.X true
    · exact ic (JointListKernel.choose_fits fit h1) rc
    exact ia (JointListKernel.absent_fits fit (fun s=>by cases s <;> assumption)) ra

theorem rootCover_false (weight : ℕ→ℕ) {I : Input} (W : Realization I) (rootSound : ∀s K U, (∀p∈K,p∈W.X s) → (∀p∈W.X s,∃l∈U,l.value=p) →
        hit weight I (I.low s) K U=false) (k : Cover) {x gs}
    (fit : Fits W x) (assigned : ∀g∈gs,∃s,∀p∈g,p∈W.X s) (ok : K19WeightedTerminal.rootCover weight I x gs k=true) : False := by
  induction k generalizing x gs with
  | close k => exact rootVerify_false weight W rootSound k fit (by simpa [K19WeightedTerminal.rootCover] using ok)
  | next l r il ir =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      simp only [K19WeightedTerminal.rootCover,Bool.and_eq_true] at ok
      obtain ⟨hl,hr⟩ := ok
      obtain ⟨s,h⟩ := assigned g List.mem_cons_self
      have rest := fun k (hh : k∈gs) => assigned k (List.mem_cons_of_mem g hh)
      cases s
      · exact il (JointListKernel.cluster_fits g fit h) rest hl
      · exact ir (JointListKernel.cluster_fits g fit h) rest hr
#print axioms rootCover_false
end K19WeightedTerminal

namespace JointSearch.ListEuler
open Finset JointListKernel
open private JointSearch.euler_mono JointSearch.upper_mono from JointSearchEuler
theorem weightedMixedReject {I : Input} {a e : ℕ} {P : Finset ℕ} {F : Bool→Finset ℕ}
    (rows : List K19MergeWeightTable.Row) (verified : rows.all (K19MergeWeightTable.good I.cutoff)=true)
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (sub : ∀s,F s⊆P) (dis : ∀s,Disjoint (F s) (F (!s)))
    (closed : ∀s p,p∈F s → ∀q∈P,q∣p+1 → q∈F s)
    (ht : 2≤I.cutoff) (den : 0 < I.capD)
    (smooth : ∀{L : Finset ℕ}, (∀p∈L,p.Prime) → (∀x∈L,I.cutoff < x) →
      (∀x∈L,∃k j:ℕ,1≤k ∧ x+1=2^k*257^j) → (∏x∈L,JointClosedCut.B x)≤(I.capN:ℚ)/I.capD)
    (window : ∀s,(I.low s:ℚ)/windowscale < euler (F s) ∧ euler (F s) < (I.high s:ℚ)/windowscale)
    (groups : List (List ℕ)) (tree : Cover) (ok : K19WeightedTerminal.rootCover (K19WeightedExamples.units I.cutoff (K19OwnerFloor.pairs rows)) I (empty I.pool) groups tree=true)
    (assigned : ∀g∈groups,∃s,∀p∈g,p∈(F s).filter (·≤I.cutoff))
    (inventory : ∀p∈P,p≤I.cutoff → ∃l∈I.pool,l.value=p)
    (above : ∀s v l,l∈I.pool → (I.above.get v).testBit l.index=true →
      l.value∈(F s).filter (·≤I.cutoff) → v∈(F s).filter (·≤I.cutoff))
    (clash : ∀s t v l,l∈I.pool → (I.clash.get v).testBit l.index=true →
      v∈(F s).filter (·≤I.cutoff) → l.value∉(F t).filter (·≤I.cutoff))
    (high : ∀ {h : ℕ} {K : List ℕ},K.Nodup → euler K.toFinset < (h:ℚ)/windowscale → highHit h K=false)
    (rounding : ∀U : List Label, cutUpper I.cutoff ((I.capN:ℚ)/I.capD) (U.map Label.value).toFinset ≤
      (upperN I.cutoff (JointListKernel.bump JointListKernel.scale I.capN I.capD) U:ℚ)/JointListKernel.scale) : False := by
  have pp : ∀p∈P,p.Prime ∧ p≠2 := fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩
  let X := fun s=>(F s).filter (·≤I.cutoff)
  have upper (s : Bool) (U : List Label) (contains : ∀p∈X s,∃l∈U,l.value=p) :
      euler (F s) ≤ (upperN I.cutoff (JointListKernel.bump JointListKernel.scale I.capN I.capD) U:ℚ)/JointListKernel.scale := by
    have incl : X s ⊆ (U.map Label.value).toFinset := by
      intro p hp
      obtain ⟨l,hl,eq⟩ := contains p hp
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,hl,eq⟩)
    have cut := JointClosedCut.prime_side_cut (a:=a) (e:=e) ht smooth pp bal (sub s) (closed s)
    exact cut.trans ((JointSearch.upper_mono ht (by positivity) incl).trans (rounding U))
  let W : Realization I :=
    { X := X
      disjoint := fun s=>Disjoint.mono (filter_subset _ _) (filter_subset _ _) (dis s)
      above := above
      clash := clash
      lower := fun s K nd contained=>high nd ((JointSearch.euler_mono (show K.toFinset⊆F s from
        fun p hp=>(mem_filter.mp (contained p (List.mem_toFinset.mp hp))).1)).trans_lt (window s).2)
      upper := by
        intro s U contained le
        have near := (window s).1.trans_le (upper s U contained)
        have sc : (0:ℚ) < JointListKernel.scale := by norm_num [JointListKernel.scale]
        have ws : (0:ℚ) < windowscale := by norm_num [windowscale]
        have neg := (div_lt_div_iff₀ ws sc).mp near
        exact (not_le_of_gt neg) (by exact_mod_cast le) }
  have exactRoots : ∀s K U, (∀p∈K,p∈W.X s) → (∀p∈W.X s,∃l∈U,l.value=p) →
        K19WeightedTerminal.hit (K19WeightedExamples.units I.cutoff (K19OwnerFloor.pairs rows)) I (I.low s) K U=false :=
    fun s K U mk mu => K19WeightedKnown.terminal I (K19WeightedExamples.units I.cutoff (K19OwnerFloor.pairs rows)) (I.low s) K U den pr bal
      (sub s) (closed s) smooth (fun _ hp big has _=>K19OwnerCharge.anchor ht rows verified pr bal
        (sub s) (closed s) hp big has) mk mu (window s).1
  apply K19WeightedTerminal.rootCover_false (K19WeightedExamples.units I.cutoff (K19OwnerFloor.pairs rows)) W exactRoots tree _ assigned ok
  constructor
  · simp [empty]
  · simp [empty]
  · intro s p hp
    obtain ⟨pf,b⟩ := mem_filter.mp (show p∈X s from hp)
    exact inventory p (sub s pf) b
  · simp [empty]

#print axioms weightedMixedReject
end JointSearch.ListEuler

namespace Official1783Nineteen
open Finset JointSearch JointListKernel JointOuterInventory
open private K19ShallowGeneral.groups_ok from K19ShallowGeneral

theorem weighted_projected_reject {I : Input} {a e d : ℕ} {P T : Finset ℕ}
    (rows : List K19MergeWeightTable.Row) (verified : rows.all (K19MergeWeightTable.good I.cutoff)=true)
    (act : Physical P T a e d) (large : 5000≤I.cutoff) (den : 0<I.capD)
    (smooth : ∀{L : Finset ℕ}, (∀p∈L,p.Prime) → (∀p∈L,I.cutoff<p) →
      (∀p∈L,∃k j:ℕ,1≤k ∧ p+1=2^k*257^j) → (∏p∈L,JointClosedCut.B p)≤(I.capN:ℚ)/I.capD)
    (listed : ∀p∈P,p≤I.cutoff → p∈I.pool.map Label.value)
    (children : ℕ→List ℕ)
    (edges : ∀p,∀q∈children p,q.Prime ∧ q≠2 ∧ q≠257 ∧ q≤p ∧ q∣p+1)
    (above_sound : ∀{X : Finset ℕ}, (∀p∈X,p∈I.pool.map Label.value) →
      (∀p∈X,∀c∈children p,c∈X) → ∀{v : ℕ} {l : Label}, l∈I.pool → l.value∈X →
      (I.above.get v).testBit l.index=true → v∈X)
    (clash_sound : ∀{X Y : Finset ℕ}, (∀p∈Y,p∈I.pool.map Label.value) →
      (∀p∈Y,∀c∈children p,c∈Y) → (∀v∈X,∀p∈Y,∀c∈children v,c∈children p → v=p) →
      ∀{v : ℕ} {l : Label},l∈I.pool → v∈X → l.value∈Y → (I.clash.get v).testBit l.index=true → False)
    (rounded : K19ShallowGeneral.good d I.low I.high=true) (tree : Cover)
    (accepted : K19WeightedTerminal.rootCover (K19WeightedExamples.units I.cutoff (K19OwnerFloor.pairs rows)) I (empty I.pool) K19FrozenPrefix.groups tree=true) : False := by
  have pr := act.primes
  have bal := act.balance
  have mandatory := act.required
  have incl := act.subset
  have closure := act.closure
  have near := act.near
  have ht : 2≤I.cutoff := by omega
  let F := fibreSide P T
  let X (s : Bool) := (F s).filter (·≤I.cutoff)
  have all : ∀s,F s⊆P := by
    intro s
    cases s <;> simp [F,fibreSide,sdiff_subset,incl]
  have disj : ∀s,Disjoint (F s) (F (!s)) := by
    intro s
    cases s
    · exact Finset.sdiff_disjoint
    · exact Finset.disjoint_sdiff
  have closed : ∀s p,p∈F s → ∀q∈P,q∣p+1 → q∈F s := by
    intro s p hp q hq hd
    cases s
    · exact mem_sdiff.mpr ⟨hq,fun qt=>(mem_sdiff.mp hp).2 ((closure p (mem_sdiff.mp hp).1 q hq hd).mpr qt)⟩
    · exact (closure p (incl hp) q hq hd).mp hp
  have ordinary : ∀p∈P,p.Prime ∧ p≠2 := fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩
  have core (q : ℕ) (prime : q.Prime) (dv : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq prime (by norm_num : Nat.Prime 257)).mp (prime.dvd_of_dvd_pow dv))
  obtain ⟨shift,_,uniq,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts ordinary core bal
  have down (s : Bool) : ∀p∈X s,∀c∈children p,c∈X s := by
    intro p hp q hq
    obtain ⟨pf,cut⟩ := mem_filter.mp hp
    obtain ⟨pq,q2,q257,small,dv⟩ := edges p q hq
    have qp := shift q pq q2 (by simpa using q257) p (all s pf) dv
    exact mem_filter.mpr ⟨closed s p pf q qp dv,small.trans cut⟩
  have unique (s r : Bool) :
      ∀v∈X s,∀p∈X r,∀c∈children v,c∈children p → v=p := by
    intro v hv p hp c hc hd
    obtain ⟨pc,c2,cz,_,cv⟩ := edges v c hc
    exact uniq c pc c2 (by simpa using cz) v (all s (mem_filter.mp hv).1) p
      (all r (mem_filter.mp hp).1) cv (edges p c hd).2.2.2.2
  have inside (s : Bool) : ∀p∈X s,p∈I.pool.map Label.value :=
    fun p hp=>listed p (all s (mem_filter.mp hp).1) (mem_filter.mp hp).2
  apply ListEuler.weightedMixedReject (I:=I) rows verified pr bal all disj closed ht den
    smooth _ K19FrozenPrefix.groups tree accepted _ _ _ _
    JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ ht den U)
  · intro s
    exact ⟨(K19ShallowGeneral.widen rounded s).1.trans_lt (near s).1,(near s).2.trans_le (K19ShallowGeneral.widen rounded s).2⟩
  · intro g hg
    exact component_assignment (I.cutoff) (K19ShallowGeneral.groups_ok g hg).1 (fun p hp=>⟨mandatory ((K19ShallowGeneral.groups_ok g hg).2 p hp).1,
      ((K19ShallowGeneral.groups_ok g hg).2 p hp).2.trans large⟩) closure
  · intro p hp le
    exact List.mem_map.mp (listed p hp le)
  · intro s v l hl hit here
    exact above_sound (inside s) (down s) hl here hit
  · intro s r v l hl hit hv hp
    exact clash_sound (inside r) (down r) (unique s r) hl hv hp hit
#print axioms weighted_projected_reject
end Official1783Nineteen

/- A finite list of dyadic cutoffs gives a rational bound for all smooth leaves.
The same proof works for every inventory ceiling. -/
namespace K19SmoothBuckets
open Finset JointClosedCut OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open private JointClosedCut.fixed_fibre from JointClosedCut

def allowed (T j : ℕ) : List ℕ → Bool
  | [] => decide (1≤j)
  | s::rest => decide (3≤2^s*257^j ∧ 2^s*257^j≤T) && allowed T (j+1) rest

def cap (j : ℕ) : List ℕ → ℚ
  | [] => (257:ℚ)^j / ((257:ℚ)^j-3)
  | s::xs =>
    let f : ℚ := ((2^s*257^j : ℕ) : ℚ)
    (f/(f-2)) * cap (j+1) xs

theorem bound (T : ℕ) (ss : List ℕ) {j : ℕ} (ok : allowed T j ss=true) {L : Finset ℕ}
    (large : ∀x∈L,T<x)
    (shape : ∀x∈L, ∃ k m : ℕ, 1≤k ∧ j ≤ m ∧ x+1=2^k*257^m) :
    (∏x∈L,B x) ≤ cap j ss := by
  classical
  induction ss generalizing j L with
  | nil =>
    exact zleaf_bound (by decide : 4≤257) j (of_decide_eq_true ok) L shape
  | cons s ss ih =>
    have h := Bool.and_eq_true_iff.mp ok
    obtain ⟨lower,upper⟩ := of_decide_eq_true h.1
    choose! k m prop using shape
    let F := L.filter (fun x=>m x=j)
    let R := L.filter (fun x=>m x≠j)
    have first := JointClosedCut.fixed_fibre (L:=F) (s:=s) (T:=T) (j:=j) lower upper
      (fun x hx=>by
        obtain ⟨inside,atJ⟩ := mem_filter.mp hx
        exact ⟨k x,atJ ▸ (prop x inside).2.2⟩)
      (fun x hx=>large x (mem_filter.mp hx).1)
    have last := ih (j:=j+1) h.2 (L:=R) (fun x hx=>large x (mem_filter.mp hx).1)
      (fun x hx=>by
        obtain ⟨inside,other⟩ := mem_filter.mp hx
        obtain ⟨pos,le,eq⟩ := prop x inside
        exact ⟨k x,m x,pos,by omega,eq⟩)
    have nonneg {U : Finset ℕ} (sub : U⊆L) : 0 ≤ ∏x∈U,B x :=
      prod_nonneg fun x hx=>B_nonneg (by have := large x (sub hx); omega)
    calc
      _ = (∏x∈F,B x) * (∏x∈R,B x) := (prod_filter_mul_prod_filter_not L (fun x=>m x=j) B).symm
      _ ≤ _ := mul_le_mul first last (nonneg (filter_subset _ _)) ((nonneg (filter_subset _ _)).trans first)

theorem at_zero (T : ℕ) (ss : List ℕ) (ok : allowed T 0 ss=true)
    {L : Finset ℕ} (large : ∀x∈L,T<x)
    (shape : ∀x∈L, ∃k j:ℕ,1≤k ∧ x+1=2^k*257^j) : (∏x∈L,B x) ≤ cap 0 ss := by
  apply bound T ss ok large
  intro x hx
  obtain ⟨k,j,hk,eq⟩ := shape x hx
  exact ⟨k,j,hk,Nat.zero_le _,eq⟩

#print axioms at_zero
end K19SmoothBuckets

/- A prime-sensitive smooth-tail estimate reusable at all inner cutoffs. -/
namespace K19PrimeSmoothRange
open Finset JointClosedCut OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def H : ℕ := 2^80
def powers : List ℕ := [80,71,63,55,47,39,31,23,15,7]
def inner (T : ℕ) : Finset ℕ := K19SmoothRoster80.roster.toFinset.filter (T<·)
def cap (T : ℕ) : ℚ := (∏p∈inner T,B p)*K19SmoothBuckets.cap 0 powers

theorem prime_bound {T : ℕ} (base : 2≤T) {L : Finset ℕ}
    (prime : ∀p∈L,p.Prime) (large : ∀p∈L,T<p)
    (shape : ∀p∈L,∃k j : ℕ,1≤k ∧ p+1=2^k*257^j) :
    (∏p∈L,B p) ≤ cap T := by
  let A := L.filter (·≤H)
  let C := L.filter fun p => ¬p≤H
  have sub : A⊆inner T := by
    intro p hp
    obtain ⟨h,le⟩ := mem_filter.mp hp
    obtain ⟨k,j,_,eq⟩ := shape p h
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (K19SmoothRoster80.covered eq le
      (PrimeRay1783Cut.noFactor_of_prime (prime p h))),large p h⟩
  have unit {p : ℕ} (lo : T<p) : 1≤B p := by
    have den : (0:ℚ)<(p:ℚ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<p by omega))
    exact (le_div_iff₀ den).mpr (by linarith)
  have first : (∏p∈A,B p)≤∏p∈inner T,B p :=
    prod_le_prod_of_subset_of_one_le sub
      (fun p h => zero_le_one.trans (unit (large p (mem_filter.mp h).1)))
      (fun p h _ => unit (mem_filter.mp h).2)
  have last := K19SmoothBuckets.at_zero H powers (by decide +kernel) (L:=C)
    (fun p h => Nat.lt_of_not_ge (mem_filter.mp h).2)
    (fun p h => shape p (mem_filter.mp h).1)
  have hc : 0≤∏p∈C,B p := prod_nonneg fun p h =>
    zero_le_one.trans (unit (large p (mem_filter.mp h).1))
  have ha : 0≤∏p∈inner T,B p := prod_nonneg fun p h => zero_le_one.trans (unit (mem_filter.mp h).2)
  exact (prod_filter_mul_prod_filter_not L (·≤H) B).symm.le.trans (mul_le_mul first last hc ha)
#print axioms prime_bound
end K19PrimeSmoothRange
