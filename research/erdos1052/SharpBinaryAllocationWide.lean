import FixedWidePrimeCutoff

/-!
The basic supply and repeated-source grouping adapt desk checker note
261736 and the public @adammcarter ancestor #1834. This file combines
those identities with the endpoint-compressed binary graph cutoff.
-/
namespace SharpBinaryAllocationWide
open Finset FixedWideBinarySlice OriginalSupply
private abbrev beta (p : ℕ) : ℚ := 1+1/p
private abbrev weight (p : ℕ) := (p+1).factorization 2
noncomputable abbrev repeatedDescendants := FixedWideKernel257.repeated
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
    fact_pow_apply Nat.prime_two, fact_pow_apply (by set_option maxRecDepth 16384 in decide : Nat.Prime 257),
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

private theorem beta_as_div (p : ℕ) (hp : 0<p) :
    beta p = ((p:ℚ)+1)/(p:ℚ) := by
  have h : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold beta
  field_simp

private theorem product_ratio {T : Finset ℕ} (hT : ∀ p∈T, p.Prime) :
    (∏ p∈T,beta p) = (∏ p∈T,((p:ℚ)+1))/(∏ p∈T,(p:ℚ)) := by
  rw [← Finset.prod_div_distrib]
  exact prod_congr rfl fun p hp => beta_as_div p (hT p hp).pos

private theorem beta_one_le (p : ℕ) : (1:ℚ) ≤ beta p := by
  unfold beta
  linarith [(show 0 ≤ (1:ℚ)/(p:ℚ) by positivity)]


private theorem balance_ratio {T : Finset ℕ} {c d : ℕ} (hp : ∀p∈T,p.Prime)
    (h : c*(∏p∈T,(p+1)) = d*(∏p∈T,p)) :
    (c:ℚ)*(∏p∈T,beta p) = (d:ℚ) := by
  have hn : ∏p∈T,(p:ℚ) ≠0 :=
    Finset.prod_ne_zero_iff.mpr fun p hin => by exact_mod_cast (hp p hin).ne_zero
  rw [product_ratio hp, ←mul_div_assoc, div_eq_iff hn]
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Nat.cast_prod]
    using congrArg (fun z : ℕ => (z:ℚ)) h



/-- Exact dyadic valuation of the full unitary-perfect equation. -/
theorem dyadic_budget {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (ha : 0<a) : (∑ p∈P,(p+1).factorization 2)=a := by
  have hz : Nat.Prime 257 := by set_option maxRecDepth 16384 in decide
  have hA : ¬2∣2^a+1 := by
    have d : 2∣2^a := dvd_pow_self 2 ha.ne'
    omega
  have hC : 1+257^e≠0 := by positivity
  have cmod : (1+257^e)%4=2 := by
    rw [Nat.add_mod,Nat.pow_mod,show (257:ℕ)%4=1 by decide,one_pow]
    decide
  have cd : 2∣1+257^e := Nat.dvd_of_mod_eq_zero (by omega)
  have c2 : (1+257^e).factorization 2=1 := by
    have lo := (Nat.prime_two.dvd_iff_one_le_factorization hC).mp cd
    have hi : ¬2≤(1+257^e).factorization 2 := by
      intro h
      have d := (Nat.prime_two.pow_dvd_iff_le_factorization hC).mpr h
      change 4∣1+257^e at d
      omega
    omega
  have prodQ : (∏p∈P,p)≠0 := prod_ne_zero_iff.mpr (fun p hp => (hP p hp).1.ne_zero)
  have prodS : (∏p∈P,(p+1))≠0 := prod_ne_zero_iff.mpr (fun p _ => Nat.succ_ne_zero p)
  have no : 2∉P := fun hp => (hP 2 hp).2.1 rfl
  have v := congrArg (fun n : ℕ => n.factorization 2) E
  change ((2^a+1)*(1+257^e)*(∏p∈P,(p+1))).factorization 2 =
    (2^(a+1)*257^e*(∏p∈P,p)).factorization 2 at v
  rw [Nat.factorization_mul (by positivity) prodS,Finsupp.add_apply,
    Nat.factorization_mul (by positivity) hC,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hA,c2,
    Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
    Nat.factorization_mul (by positivity) prodQ,Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    fact_pow_apply Nat.prime_two,fact_pow_apply hz,fact_prod_primes (fun p hp => (hP p hp).1),if_neg no] at v
  norm_num at v
  omega

/-- The wide-prime-count hypothesis used by the cutoff is necessary whenever
the binary exponent is uniformly bounded. -/
theorem twice_wide_le {a e : ℕ} {P U : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (ha : 0<a) (sub : U⊆P) : 2*(U.filter (fun p => 4∣p+1)).card≤a := by
  let S:=U.filter (fun p => 4∣p+1)
  have ssub : S⊆P := (filter_subset ..).trans sub
  have each (p : ℕ) (hp : p∈S) : 2≤(p+1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp (mem_filter.mp hp).2
  have ine:=Finset.sum_le_sum each
  have small := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p+1).factorization 2)
    ssub (fun p _ _ => Nat.zero_le _)
  rw [dyadic_budget hP E ha] at small
  simpa [S,Nat.mul_comm] using ine.trans small

/-- With exactly j binary copies of 257 (counting the binary seed),
the dyadic charge k lies at the unique adjacent power below 257^j.
The number of wide ordinary binary primes then bounds the binary
exponent effectively, independently of the repeated exponent. -/
theorem sharp_cutoff {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (ha : 0<a) (he : 0<e) (hSeed : (2^a+1).factorization 257=1) :
    let T:=repeatedDescendants P e
    let U:=P\T
    let k:=∑p∈T,(p+1).factorization 2
    let j:=1+∑p∈U,(p+1).factorization 257
    let W:=(U.filter (fun p => 4∣p+1)).card
    (2:ℚ)^k*((((2:ℚ)^a+1)/2^a)*(∏p∈U,((p:ℚ)+1)/p))=(257:ℚ)^j ∧
    (257:ℚ)^j*((((257:ℚ)^e+1)/257^e)*(∏p∈T,((p:ℚ)+1)/p))=(2:ℚ)^(k+1) ∧
    2^k<257^j ∧ 257^j<2^(k+1) ∧ 2^a≤cap (2*(W+(j-1))+1) (2^k) := by
  classical
  let C := 1+257^e
  let T := repeatedDescendants P e
  have sub : T⊆P := Finset.filter_subset _ _
  have hz : Nat.Prime 257 := by set_option maxRecDepth 16384 in decide
  have core (q : ℕ) (hq : q.Prime) (hd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  have excl {p : ℕ} (hne : p≠257) : p∉({257}:Finset ℕ) := by simpa using hne
  have primeP (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 := ⟨(hP p hp).1,(hP p hp).2.1⟩
  obtain ⟨shift, _, unique, _, _, square, root, separate⟩ := facts primeP core E
  have hRoot {p : ℕ} (hp : p∈P) (hd : p∣C) : p∈T :=
    mem_filter.mpr ⟨hp,p,hp,hd,Relation.ReflTransGen.refl⟩
  have hShift {p q : ℕ} (hp : p∈T) (hq : q∈P) (hd : q∣p+1) : q∈T := by
    obtain ⟨hpP,r,hr,hrC,path⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hq,r,hr,hrC,path.tail ⟨hpP,hq,hd⟩⟩
  have hin {q : ℕ} (hq : q∈T) : q∣C ∨ ∃ p∈T,q∣p+1 := by
    obtain ⟨_,r,hr,hrC,path⟩ := mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hrC
    | tail prev step => exact Or.inr ⟨_,mem_filter.mpr ⟨step.1,r,hr,hrC,prev⟩,step.2.2⟩
  let X := C * ∏p∈T,(p+1)
  have hC : C≠0 := by dsimp [C]; positivity
  have hTprod : ∏p∈T,(p+1) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hX : X≠0 := mul_ne_zero hC hTprod
  have supp (p : ℕ) (hp : p.Prime) (hp2 : p≠2) (hp257 : p≠257) : p∣X ↔ p∈T := by
    constructor
    · intro hd
      rcases hp.dvd_mul.mp hd with d | d
      · exact hRoot (root p hp hp2 (excl hp257) d) d
      · obtain ⟨r,hr,hrd⟩ := (hp.prime.dvd_finsetProd_iff _).mp d
        exact hShift hr (shift p hp hp2 (excl hp257) r (sub hr) hrd) hrd
    · intro h
      rcases hin h with d | ⟨r,hr,rd⟩
      · exact d.mul_right _
      · exact (rd.trans (dvd_prod_of_mem (fun z : ℕ => z+1) hr)).mul_left C
  have hXdiv : X ∣ (2^a+1)*C*(∏p∈P,(p+1)) := mul_dvd_mul
    (dvd_mul_left C (2^a+1)) (prod_dvd_prod_of_subset T P (fun p : ℕ => p+1) sub)
  have hSimple (p : ℕ) (hp : p∈T) : ¬p^2∣X := by
    intro hd
    obtain ⟨pr,ne2,nez⟩ := hP p (sub hp)
    exact S_sq primeP core E pr ne2 (excl nez) ((by simpa only [pow_two] using hd : p*p∣X).trans hXdiv)
  have hgroup := grouped hX (fun p hp => hP p (sub hp)) supp hSimple
  have hC257 : ¬257∣C := by
    dsimp [C]
    rw [add_comm,Nat.dvd_add_right (dvd_pow_self 257 he.ne')]
    decide
  have hCmod : C%4=2 := by
    dsimp [C]
    rw [Nat.add_mod,Nat.pow_mod,show (257:ℕ)%4=1 by decide,one_pow]
    decide
  have hC2d : 2∣C := Nat.dvd_of_mod_eq_zero (by omega)
  have hC2 : C.factorization 2=1 := by
    have lo := (Nat.prime_two.dvd_iff_one_le_factorization hC).mp hC2d
    have hi : ¬2 ≤ C.factorization 2 := by
      intro h
      have h4 := (Nat.prime_two.pow_dvd_iff_le_factorization hC).mpr h
      change 4∣C at h4
      omega
    omega
  have fac257 := congrArg (fun x : ℕ => x.factorization 257) E
  have hPprod : ∏p∈P,(p+1) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hPlain : ∏p∈P,p ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  have hNo : 257∉P := fun hp => (hP 257 hp).2.2 rfl
  change ((2^a+1)*C*(∏p∈P,(p+1))).factorization 257 =
    (2^(a+1)*257^e*(∏p∈P,p)).factorization 257 at fac257
  rw [Nat.factorization_mul (by positivity : (2^a+1)*C ≠ 0) hPprod,Finsupp.add_apply,
    Nat.factorization_mul (by positivity : 2^a+1 ≠ 0) hC,Finsupp.add_apply,
    hSeed,Nat.factorization_eq_zero_of_not_dvd hC257,
    Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
    Nat.factorization_mul (by positivity : 2^(a+1)*257^e ≠ 0) hPlain,Finsupp.add_apply,
    Nat.factorization_mul (by positivity : 2^(a+1) ≠ 0) (by positivity : 257^e ≠ 0),
    Finsupp.add_apply, fact_pow_apply Nat.prime_two, fact_pow_apply hz,
    fact_prod_primes (fun p hp => (hP p hp).1) 257,
    if_neg hNo] at fac257
  norm_num at fac257
  have hX2 : X.factorization 2=(∑p∈T,weight p)+1 := by
    dsimp only [X,weight]
    rw [Nat.factorization_mul hC hTprod,Finsupp.add_apply,hC2,
      Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),add_comm]
  have hX257 : X.factorization 257=∑p∈T,(p+1).factorization 257 := by
    dsimp only [X]
    rw [Nat.factorization_mul hC hTprod,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hC257,
      Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),zero_add]
  rw [hX2,hX257] at hgroup
  let d := 1 + ∑ p∈P\T,(p+1).factorization 257
  have combined := Finset.sum_sdiff (s₁:=T) (s₂:=P) (f:=fun r : ℕ => (r+1).factorization 257) sub
  have de : d≤e := by dsimp [d]; omega
  have val : (∑p∈T,(p+1).factorization 257)=e-d := by dsimp [d]; omega
  rw [val] at hgroup
  let U := P\T
  have closed {p : ℕ} (hp : p∈U) (q : ℕ) (pr : q.Prime) (h2 : q≠2)
      (hzq : q≠257) (hd : q∣p+1) : q∈U := by
    obtain ⟨pP,pOut⟩ := mem_sdiff.mp hp
    refine mem_sdiff.mpr ⟨shift q pr h2 (excl hzq) p pP hd,?_⟩
    intro inT
    rcases hin inT with fromSeed | ⟨r,rIn,rDiv⟩
    · exact separate q pr h2 (excl hzq) fromSeed p pP hd
    · exact pOut (unique q pr h2 (excl hzq) r (sub rIn) p pP rDiv hd ▸ rIn)
  let k:=∑p∈T,weight p
  let W:=(U.filter (fun p => 4∣p+1)).card
  change (2:ℚ)^k*((((2:ℚ)^a+1)/2^a)*(∏p∈U,((p:ℚ)+1)/p))=(257:ℚ)^d ∧
    (257:ℚ)^d*((((257:ℚ)^e+1)/257^e)*(∏p∈T,((p:ℚ)+1)/p))=(2:ℚ)^(k+1) ∧
    2^k<257^d ∧ 257^d<2^(k+1) ∧ 2^a≤cap (2*(W+(d-1))+1) (2^k)
  let A : ℚ := (2:ℚ)^a
  let M : ℚ := (257:ℚ)^(e-d)
  let J : ℚ := (257:ℚ)^d
  let K : ℚ := (2:ℚ)^k
  let B := ∏p∈T,beta p
  let F := ∏p∈U,beta p
  have hA : 0<A := by dsimp [A]; positivity
  have hM : 0<M := by dsimp [M]; positivity
  have hK : 0<K := by dsimp [K]; positivity
  have eM : (257:ℚ)^e=J*M := by dsimp [J,M];rw [←pow_add,Nat.add_sub_of_le de]
  have partFixed : B*(1+J*M) = 2*K*M := by
    have h := balance_ratio (fun p hp => (hP p (sub hp)).1) hgroup
    simpa only [C,X,B,k,M,K,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
      Nat.cast_ofNat,pow_succ',eM,mul_comm (1+J*M)] using h
  have setEq : U∪T=P := sdiff_union_of_subset sub
  have prodEq : ∏p∈P,beta p=F*B := by
    change ∏p∈P,beta p=(∏p∈U,beta p)*(∏p∈T,beta p)
    rw [←setEq,prod_union Finset.sdiff_disjoint]
  have all : (A+1)*(1+J*M)*(F*B)=2*A*(J*M) := by
    have h:=balance_ratio (fun p hp => (hP p hp).1) E
    rw [prodEq] at h
    simpa only [A,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
      Nat.cast_ofNat,pow_succ',mul_assoc,eM] using h
  have exactU : K*((A+1)*F)=A*J := by
    apply mul_right_cancel₀ hM.ne'
    apply mul_left_cancel₀ (by norm_num : (2:ℚ)≠0)
    calc
      _ = ((A+1)*F)*(2*K*M) := by ring
      _ = (A+1)*(1+J*M)*(F*B) := by rw [←partFixed];ring
      _ = 2*A*(J*M) := all
      _ = _ := by ring
  have hB : 1≤B := one_le_prod fun p _ => beta_one_le p
  have hF : 1≤F := one_le_prod fun p _ => beta_one_le p
  have top : J<2*K := by
    apply (mul_lt_mul_iff_left₀ hM).mp
    have pos : 0<1+J*M := by dsimp [J,M];positivity
    have up := mul_le_mul_of_nonneg_right hB pos.le
    nlinarith only [partFixed,up]
  have low : K<J := by
    apply (mul_lt_mul_iff_right₀ hA).mp
    have up := mul_le_mul_of_nonneg_left hF (show 0≤A+1 by positivity)
    have val := mul_le_mul_of_nonneg_left up hK.le
    nlinarith only [exactU,val,hK]
  have fprod : (∏p∈U,((p:ℚ)+1)/p)=F := by
    apply prod_congr rfl
    intro p hp
    exact (beta_as_div p (hP p (mem_sdiff.mp hp).1).1.pos).symm
  have bin : K*(((A+1)/A)*(∏p∈U,((p:ℚ)+1)/p))=J := by
    rw [fprod]
    field_simp [hA.ne']
    linear_combination exactU
  have tprod : (∏p∈T,((p:ℚ)+1)/p)=B := by
    apply prod_congr rfl
    intro p hp
    exact (beta_as_div p (hP p (sub hp)).1.pos).symm
  have exactT : J*((((257:ℚ)^e+1)/257^e)*(∏p∈T,((p:ℚ)+1)/p))=(2:ℚ)^(k+1) := by
    rw [tprod,eM,pow_succ']
    change J*(((J*M+1)/(J*M))*B)=2*K
    have hJ : 0<J := by dsimp [J];positivity
    calc
      _ = (B*(1+J*M))/M := by field_simp [hJ.ne',hM.ne'] <;> ring
      _ = 2*K := by rw [partFixed,mul_div_cancel_right₀ _ hM.ne']
  change (2:ℚ)^k < (257:ℚ)^d at low
  refine ⟨bin,exactT,by exact_mod_cast low,?_,?_⟩
  · have eqK : 2*K=(2:ℚ)^(k+1) := by simp [K,pow_succ']
    rw [eqK] at top
    change (257:ℚ)^d < (2:ℚ)^(k+1) at top
    exact_mod_cast top
  · have count : (U.filter (fun p => 257∣p+1)).card≤d-1 := by
      have graph := Finset.sum_le_sum (s:=U) (f:=fun p => if 257∣p+1 then 1 else 0)
        (g:=fun p => (p+1).factorization 257) (fun p _ => by
          by_cases hd : 257∣p+1
          · simpa [hd] using (hz.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp hd
          · simp [hd])
      simpa [d,U] using graph
    apply wide_prime_cutoff (P:=U) (z:=257) (A:=257^d) (B:=2^k)
      ha (fun p hp => primeP p (mem_sdiff.mp hp).1) (fun hp => hNo (mem_sdiff.mp hp).1)
      (fun r pr r2 rz p hp => closed hp r pr r2 rz)
      (fun r hr => by
        have rp := hP r (mem_sdiff.mp hr).1
        intro p hp q hq
        exact unique r rp.1 rp.2.1 (excl rp.2.2) p (mem_sdiff.mp hp).1 q (mem_sdiff.mp hq).1)
      (fun r pr r2 rz p hp => square r pr r2 (excl rz) p (mem_sdiff.mp hp).1)
      le_rfl count (by positivity) le_rfl
    push_cast
    exact bin

/-- A positive binary allocation rules out h=1, where h=k+1. -/
theorem dyadic_exponent_at_least_eight {j k : ℕ} (hj : 0<j) (up : 257^j<2^(k+1)) : 8≤k := by
  have a : 257≤257^j := by
    change 257^1≤257^j
    exact Nat.pow_le_pow_right (by decide) hj
  by_contra! small
  have b : 2^(k+1)≤2^8 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

#print axioms dyadic_budget
#print axioms twice_wide_le
#print axioms sharp_cutoff
#print axioms dyadic_exponent_at_least_eight
/-- Consecutive vertices are connected by an exact dyadic prime-supply link. -/
def generalized : List ℕ→Prop
  | [] => True
  | [_] => True
  | b::q::ps => (∃ s : ℕ, 0<s ∧ q+1=2^s*b) ∧ generalized (q::ps)

private theorem chain_data (b : ℕ) (ps : List ℕ)
    (pr : ∀ p∈b::ps, p.Prime ∧ p≠257) (shape : generalized (b::ps)) :
    NoSingleBinaryPath.grows (b::ps) ∧
    ((b::ps).map (fun p => (p+1).factorization 257)).sum=(b+1).factorization 257 := by
  induction ps generalizing b with
  | nil => simp [NoSingleBinaryPath.grows]
  | cons q ps ih =>
    obtain ⟨⟨s,sp,link⟩,next⟩ := shape
    have tail := ih q (fun p hp => pr p (List.mem_cons_of_mem _ hp)) next
    have bp := pr b (List.mem_cons_self ..)
    have p257 : Nat.Prime 257 := by set_option maxRecDepth 16384 in decide
    have clean : (q+1).factorization 257=0 := Nat.factorization_eq_zero_of_not_dvd (by
      intro d
      rw [link] at d
      rcases p257.dvd_mul.mp d with d|d
      · exact (by decide : (257:ℕ)≠2) ((Nat.prime_dvd_prime_iff_eq p257 Nat.prime_two).mp (p257.dvd_of_dvd_pow d))
      · exact bp.2 ((Nat.prime_dvd_prime_iff_eq p257 bp.1).mp d).symm)
    have growth : 2*b≤q+1 := by
      rw [link]
      exact Nat.mul_le_mul_right b (show 2^1≤2^s from Nat.pow_le_pow_right (by decide) sp)
    refine ⟨⟨growth,tail.1⟩,?_⟩
    change (b+1).factorization 257+((q::ps).map (fun p => (p+1).factorization 257)).sum=_
    rw [tail.2,clean,Nat.add_zero]

private theorem list_mass (xs : List ℕ) :
    (xs.map (fun p : ℕ => ((p:ℚ)+1)/p)).prod=NoSingleBinaryPath.euler xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons,List.prod_cons,NoSingleBinaryPath.euler,ih]

/-- Directly from the candidate equation and the single 257 in the binary
seed, the whole binary region cannot be one generalized path at index ≥2. -/
theorem no_single_generalized_path {a e b : ℕ} {P : Finset ℕ} {ps : List ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (ha : 0<a) (he : 0<e) (hSeed : (2^a+1).factorization 257=1)
    (setPath : P\repeatedDescendants P e=(b::ps).toFinset)
    (distinct : (b::ps).Nodup) (shape : generalized (b::ps))
    (charged : 2≤1+∑p∈P\repeatedDescendants P e,(p+1).factorization 257) : False := by
  classical
  let T:=repeatedDescendants P e
  let U:=P\T
  let j:=1+∑p∈U,(p+1).factorization 257
  let k:=∑p∈T,(p+1).factorization 2
  have hj : 2≤j := charged
  have us : U=(b::ps).toFinset := setPath
  have mem {r : ℕ} (hr : r∈b::ps) : r∈U := by rw [us];exact List.mem_toFinset.mpr hr
  have data := chain_data b ps (fun p hp => by
    have h:=hP p (mem_sdiff.mp (mem hp)).1
    exact ⟨h.1,h.2.2⟩) shape
  have init : b∈U := mem List.mem_cons_self
  have bp := hP b (mem_sdiff.mp init).1
  have e1 : (∑p∈U,(p+1).factorization 257)=(b+1).factorization 257 := by
    rw [us,List.sum_toFinset _ distinct]
    exact data.2
  have headCharge : j-1=(b+1).factorization 257 := by dsimp [j];omega
  have p257 : Nat.Prime 257 := by set_option maxRecDepth 16384 in decide
  have md : 257^(j-1)∣b+1 :=
    (p257.pow_dvd_iff_le_factorization (Nat.succ_ne_zero b)).mpr headCharge.le
  have even : 2∣b+1 := by
    obtain ⟨t,ht⟩:=bp.1.odd_of_ne_two bp.2.1
    exact ⟨t+1,by omega⟩
  have co := (show Nat.Coprime 2 257 by decide).pow_right (j-1)
  have size := Nat.le_of_dvd (Nat.succ_pos b) (co.mul_dvd_of_dvd_of_dvd even md)
  have pos : 1≤∑p∈U,(p+1).factorization 2 := by
    have val := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero b)).mp even
    exact val.trans (Finset.single_le_sum (fun p _ => Nat.zero_le ((p+1).factorization 2)) init)
  have sub : T⊆P := by exact filter_subset _ _
  have sum:=sum_sdiff (s₁:=T) (s₂:=P) (f:=fun p => (p+1).factorization 2) sub
  rw [dyadic_budget hP E ha] at sum
  change (∑p∈U,(p+1).factorization 2)+k=a at sum
  obtain ⟨bin,_,lo,up,_⟩ := sharp_cutoff hP E ha he hSeed
  change (2:ℚ)^k*((((2:ℚ)^a+1)/2^a)*(∏p∈U,((p:ℚ)+1)/p))=(257:ℚ)^j at bin
  change 2^k<257^j at lo
  change 257^j<2^(k+1) at up
  have hk : 9≤k := by
    have lb : 257^2≤257^j := Nat.pow_le_pow_right (by decide) hj
    by_contra! small
    have ub : 2^(k+1)≤2^9 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  apply NoSingleBinaryPath.impossible_chain (a:=a) (b:=b) ps hj hk (by omega) lo size data.1
  rw [us,List.prod_toFinset _ distinct,list_mass] at bin
  have ap : (2:ℚ)^a≠0 := by positivity
  have kp : (2:ℚ)^k≠0 := by positivity
  have frac : ((2:ℚ)^a+1)/2^a=1+1/2^a := by field_simp
  rw [frac] at bin
  exact (div_eq_iff kp).mpr (by simpa [mul_comm] using bin.symm)

#print axioms no_single_generalized_path

end SharpBinaryAllocationWide
