import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.Tactic

/-! Ordinary descendants of a divisor of the repeated 257 source. -/
namespace RepeatedSource257
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- Root a fibre at the ordinary primes dividing F and close downwards along
all ordinary prime divisors of each shift. -/
noncomputable def descendants (P : Finset ℕ) (F : ℕ) : Finset ℕ := by
  classical
  exact P.filter (fun p => ∃ r∈P, r∣F ∧
    Relation.ReflTransGen (fun x y => x∈P ∧ y∈P ∧ y∣x+1) r p)

/- The grouping calculation is adapted from Erdos1052MiddleAllocation.grouped
in checker-991.lean; the root set here is the chosen repeated-source divisor. -/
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

/-- Exact forest cancellation from the original unitary balance. Both charges
are the actual sums of valuations on the canonical descendant set. -/
theorem fibre_product {a e F : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (divF : F∣1+257^e) (f2 : ¬2∣F) (f257 : ¬257∣F) :
    let T := descendants P F
    F*(∏p∈T,(p+1)) =
      2^(∑p∈T,(p+1).factorization 2) * 257^(∑p∈T,(p+1).factorization 257) * ∏p∈T,p := by
  classical
  let T := descendants P F
  have sub : T⊆P := Finset.filter_subset _ _
  have posF : F≠0 := fun h => f2 (h ▸ dvd_zero 2)
  have hz : Nat.Prime 257 := by norm_num
  have core (q : ℕ) (hq : q.Prime) (hd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  have excl {p : ℕ} (hne : p≠257) : p∉({257}:Finset ℕ) := by simpa using hne
  have primeP (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 := ⟨(hP p hp).1,(hP p hp).2.1⟩
  obtain ⟨shift,_,_,_,_,_,root,_⟩ := facts primeP core bal
  have hRoot {p : ℕ} (hp : p∈P) (hd : p∣F) : p∈T :=
    mem_filter.mpr ⟨hp,p,hp,hd,Relation.ReflTransGen.refl⟩
  have hShift {p q : ℕ} (hp : p∈T) (hq : q∈P) (hd : q∣p+1) : q∈T := by
    obtain ⟨hpP,r,hr,hrF,path⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hq,r,hr,hrF,path.tail ⟨hpP,hq,hd⟩⟩
  have hin {q : ℕ} (hq : q∈T) : q∣F ∨ ∃ p∈T,q∣p+1 := by
    obtain ⟨_,r,hr,hrF,path⟩ := mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hrF
    | tail prev step => exact Or.inr ⟨_,mem_filter.mpr ⟨step.1,r,hr,hrF,prev⟩,step.2.2⟩
  let X := F * ∏p∈T,(p+1)
  have hprod : ∏p∈T,(p+1) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hX : X≠0 := mul_ne_zero posF hprod
  have supp (p : ℕ) (hp : p.Prime) (hp2 : p≠2) (hp257 : p≠257) : p∣X ↔ p∈T := by
    constructor
    · intro hd
      rcases hp.dvd_mul.mp hd with d | d
      · exact hRoot (root p hp hp2 (excl hp257) (d.trans divF)) d
      · obtain ⟨r,hr,hrd⟩ := (hp.prime.dvd_finsetProd_iff _).mp d
        exact hShift hr (shift p hp hp2 (excl hp257) r (sub hr) hrd) hrd
    · intro h
      rcases hin h with d | ⟨r,hr,rd⟩
      · exact d.mul_right _
      · exact (rd.trans (dvd_prod_of_mem (fun z : ℕ => z+1) hr)).mul_left F
  have hXdiv : X ∣ (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) :=
    mul_dvd_mul (dvd_mul_of_dvd_right divF _) (prod_dvd_prod_of_subset T P _ sub)
  have hSimple (p : ℕ) (hp : p∈T) : ¬p^2∣X := by
    intro hd
    obtain ⟨pr,ne2,nez⟩ := hP p (sub hp)
    exact S_sq primeP core bal pr ne2 (excl nez) ((by simpa only [pow_two] using hd : p*p∣X).trans hXdiv)
  have hgroup := grouped hX (fun p hp => hP p (sub hp)) supp hSimple
  have valuation (q : ℕ) (nq : ¬q∣F) : X.factorization q=∑p∈T,(p+1).factorization q := by
    dsimp only [X]
    rw [Nat.factorization_mul posF hprod,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nq,
      Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),zero_add]
  rw [valuation 2 f2,valuation 257 f257] at hgroup
  exact hgroup

theorem euler_mass {a e F : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (divF : F∣1+257^e) (f2 : ¬2∣F) (f257 : ¬257∣F) :
    let T := descendants P F
    (∏p∈T,((p:ℚ)+1)/(p:ℚ)) =
      (2:ℚ)^(∑p∈T,(p+1).factorization 2) * (257:ℚ)^(∑p∈T,(p+1).factorization 257) / F := by
  classical
  let T := descendants P F
  have hn := fibre_product hP bal divF f2 f257
  have eq := congrArg (fun n : ℕ => (n:ℚ)) hn
  have fp : (F:ℚ)≠0 := by exact_mod_cast (show F≠0 from fun h => f2 (h ▸ dvd_zero 2))
  have sub : T⊆P := Finset.filter_subset _ _
  have den : (∏p∈T,(p:ℚ))≠0 :=
    prod_ne_zero_iff.mpr (fun p hp => by exact_mod_cast (hP p (sub hp)).1.ne_zero)
  change (∏p∈T,((p:ℚ)+1)/(p:ℚ)) = _
  rw [Finset.prod_div_distrib]
  apply (div_eq_div_iff den fp).mpr
  push_cast at eq
  simpa only [mul_comm (F:ℚ)] using eq


theorem edge_iff {a e F p q : ℕ} {P : Finset ℕ}
    (hP : ∀ w∈P,w.Prime ∧ w≠2 ∧ w≠257)
    (bal : (2^a+1)*(1+257^e)*(∏w∈P,(w+1))=2^(a+1)*257^e*(∏w∈P,w))
    (divF : F∣1+257^e) (pp:p∈P) (qq:q∈P) (edge:q∣p+1) :
    p∈descendants P F ↔ q∈descendants P F := by
  classical
  have hk : ∀ w : ℕ,w.Prime → w∣257^e → w∈({257}:Finset ℕ) :=
    fun w hw hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hw (by norm_num)).mp
      (hw.dvd_of_dvd_pow hd))
  have primeP (w : ℕ) (hw : w∈P) : w.Prime ∧ w≠2 := ⟨(hP w hw).1,(hP w hw).2.1⟩
  obtain ⟨_,_,unique,_,_,_,_,seed⟩ := facts primeP hk bal
  obtain ⟨pr,neq2,neq257⟩ := hP q qq
  have nz : q∉({257}:Finset ℕ) := by simpa using neq257
  constructor
  · rintro h
    obtain ⟨_,r,hr,rd,path⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨qq,r,hr,rd,path.tail ⟨pp,qq,edge⟩⟩
  · intro h
    obtain ⟨_,r,hr,rd,path⟩ := mem_filter.mp h
    cases path with
    | refl => exact (seed _ pr neq2 nz (rd.trans divF) p pp edge).elim
    | tail prev step =>
      have eq := unique _ pr neq2 nz _ step.1 p pp step.2.2 edge
      subst p
      exact mem_filter.mpr ⟨step.1,r,hr,rd,prev⟩

theorem base_source {t u : ℕ} (ht:0<t) (hu:Odd u) :
    let F := (257^t+1)/2
    2*F=257^t+1 ∧ 1<F ∧ ¬2∣F ∧ ¬257∣F ∧ F∣1+257^(t*u) := by
  have hM := (by decide : 257 ≡ 1 [MOD 4]).pow t
  rw [one_pow] at hM
  change 257^t%4=1 at hM
  have h2 : 2*((257^t+1)/2)=257^t+1 := by omega
  have hlow : 257 ≤ 257^t := by
    simpa using Nat.pow_le_pow_right (by decide : 0<257) (show 1≤t by omega)
  have dz : 257 ∣ 257^t := dvd_pow_self _ ht.ne'
  have sub : (257^t+1)/2 ∣ 257^t+1 := by
    exact ⟨2,by rw [mul_comm]; exact h2.symm⟩
  refine ⟨h2,by omega,by omega,?_,?_⟩
  · intro h
    have hd := h.trans sub
    omega
  · have d := hu.nat_add_dvd_pow_add_pow (257^t) 1
    rw [one_pow,←pow_mul] at d
    simpa [add_comm] using sub.trans d

#print axioms euler_mass
#print axioms edge_iff
#print axioms base_source
end RepeatedSource257

namespace RepeatedDyadicTransfer

theorem normalize {s k : ℕ} {M R h δ : ℚ}
    (mass : 1≤M ∧ M≤2) (_radius : 0<δ ∧ δ≤1)
    (tiny : 0<h ∧ h≤δ/16) (band : 1+δ<R ∧ R<2-δ)
    (exactMass : ((1+h)*M*R)*(2:ℚ)^k=2^(s+1)) :
    s=k ∧ (1+h)*M*R=2 := by
  have hm : 0<M := by linarith [mass.1]
  have hr : 0<R := by linarith [band.1,_radius.1]
  have low : 1<(1+h)*M*R := by
    calc
      1 < R := by linarith [band.1,_radius.1]
      _ ≤ (1+h)*M*R := by
        apply le_mul_of_one_le_left hr.le
        calc
          (1:ℚ) ≤ M := mass.1
          _ ≤ (1+h)*M := le_mul_of_one_le_left hm.le (by linarith [tiny.1])
  have high : (1+h)*M*R < 4 := by
    calc
      _ ≤ ((1+δ/16)*2)*(2-δ) := by gcongr <;> linarith [mass.2,tiny.1,tiny.2,band.2]
      _ < 4 := by nlinarith [sq_nonneg δ,_radius.1]
  have hp : 0<(2:ℚ)^k := by positivity
  have same : s=k := by
    rcases lt_trichotomy s k with less|eq|greater
    · have p := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show s+1≤k by omega)
      rw [←exactMass] at p
      nlinarith [mul_pos (sub_pos.mpr low) hp]
    · exact eq
    · have p := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show k + 2 ≤ s + 1 from by omega)
      rw [←exactMass,pow_add] at p
      norm_num at p
      nlinarith [mul_pos (sub_pos.mpr high) hp]
  subst s
  rw [pow_succ] at exactMass
  have nul : ((1+h)*M*R-2)*(2:ℚ)^k=0 := by linear_combination exactMass
  exact ⟨rfl,sub_eq_zero.mp ((mul_eq_zero.mp nul).resolve_right hp.ne')⟩

theorem windows {M N R h x y δ : ℚ}
    (mass : 1≤M ∧ M≤2) (other : 0≤N ∧ N≤2) (rad : 0<δ ∧ δ≤1)
    (fac : 0<h ∧ h≤δ/16) (smallx : 0≤x ∧ x≤δ/16) (smally : 0≤y ∧ y≤δ/16)
    (range : 1<R ∧ R<2) (id : (1+h)*M*R=2)
    (total : M*N*(1+x)*(1+y)=2) :
    2/R-δ<M ∧ M<2/R+δ ∧ R-δ<N ∧ N<R+δ := by
  have hr : R≠0 := by linarith [range.1]
  have hm : M≠0 := by linarith [mass.1]
  have split : 2/R=(1+h)*M := (div_eq_iff hr).mpr id.symm
  have nul : M*(N*(1+x)*(1+y)-R*(1+h))=0 := by
    linear_combination total-id
  have complement := sub_eq_zero.mp ((mul_eq_zero.mp nul).resolve_left hm)
  have hmH : h*M ≤ δ/8 := by
    calc
      h*M ≤ (δ/16)*2 := by gcongr <;> linarith [fac.1,fac.2,mass.2]
      _ = δ/8 := by ring
  have hR : R*h ≤ δ/8 := by
    calc
      R*h ≤ 2*(δ/16) := by gcongr <;> linarith [fac.1,fac.2,range.2]
      _ = δ/8 := by ring
  have hxy : x*y≤x := mul_le_of_le_one_right smallx.1 (by linarith [smally.2,rad.2])
  have nx : 0≤x+y+x*y := by nlinarith [mul_nonneg smallx.1 smally.1,smallx.1,smally.1]
  have nxu : N*(x+y+x*y)≤3*δ/8 := by
    calc
      _ ≤ 2*(3*δ/16) := by gcongr <;> linarith [other.2,smallx.2,smally.2,hxy]
      _ = 3*δ/8 := by ring
  have comp : N-R=R*h-N*(x+y+x*y) := by linear_combination complement
  rw [split]
  constructor
  · linarith [hmH,rad.1]
  constructor
  · nlinarith [mul_nonneg fac.1.le (by linarith [mass.1] : 0≤M),rad.1]
  constructor
  · linarith [comp,nxu,mul_nonneg (by linarith [range.1] : 0≤R) fac.1.le,rad.1]
  · linarith [comp,hR,mul_nonneg other.1 nx,rad.1]

end RepeatedDyadicTransfer

namespace RepeatedDyadicTransfer

theorem deficit {M h : ℚ} {t c s : ℕ}
    (small : 0<h ∧ h<1) (mass : 1≤M ∧ M≤2) (sp:0<s)
    (eq : (1+h)*M*(257:ℚ)^t=2^(s+1)*257^c) :
    c<t ∧ (1+h)*M*(257:ℚ)^(t-c)=2^(s+1) := by
  have ub : (1+h)*M<4 := by
    calc
      _ ≤ (1+h)*2 := mul_le_mul_of_nonneg_left mass.2 (by linarith [small.1])
      _ < 4 := by linarith [small.2]
  have pow4 : (4:ℚ)≤2^(s+1) := by
    calc
      (4:ℚ)=2^2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have ct : c<t := by
    by_contra! hct
    have cmp : (257:ℚ)^t≤257^c := pow_le_pow_right₀ (by norm_num) hct
    have lower : 4*(257:ℚ)^t≤2^(s+1)*257^c := by gcongr
    rw [←eq] at lower
    exact (not_le_of_gt (mul_lt_mul_of_pos_right ub (by positivity : (0:ℚ)<257^t))) lower
  refine ⟨ct,?_⟩
  have plus : t=t-c+c := by omega
  have hpow : (257:ℚ)^t=257^(t-c)*257^c := by rw [←pow_add,←plus]
  rw [hpow,←mul_assoc] at eq
  exact mul_right_cancel₀ (by positivity : (257:ℚ)^c≠0) eq

private theorem grow_le {A B d : ℕ} (h:A*256^d ≤ B*257^d) (r : ℕ) :
    A*256^(d+r) ≤ B*257^(d+r) := by
  rw [pow_add,pow_add,←mul_assoc,←mul_assoc]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide) _)

private theorem grow_lt {A B d : ℕ} (h:A*256^d < B*257^d) (r : ℕ) :
    A*256^(d+r) < B*257^(d+r) := by
  rw [pow_add,pow_add,←mul_assoc,←mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right h (by positivity : 0<256^r)).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

private theorem endpoint_block {d l u n : ℕ} (dl:l≤d) (du:d≤u)
    (left:(2^36+1)*2^n*256^l < 2^36*257^l)
    (right:2^36*257^u < (2^37-1)*2^n*256^u) :
    (2^36+1)*2^(Nat.log2 (257^d)) < 2^36*257^d ∧
    2^36*257^d < (2^37-1)*2^(Nat.log2 (257^d)) := by
  have lk := grow_lt left (d-l)
  rw [show l+(d-l)=d by omega] at lk
  have uk : 2^36*257^d < (2^37-1)*2^n*256^d := by
    by_contra! h
    have c := grow_le h (u-d)
    rw [show d+(u-d)=u by omega] at c
    omega
  have pk : 2^(8*d+n) = 256^d*2^n := by rw [pow_add,pow_mul]; norm_num
  have l' : (2^36+1)*2^(8*d+n) < 2^36*257^d := by
    rw [pk]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using lk
  have u' : 2^36*257^d < (2^37-1)*2^(8*d+n) := by
    rw [pk]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using uk
  have ord : (257^d).log2=8*d+n := by
    apply (Nat.log2_eq_iff (by positivity)).mpr
    constructor
    · norm_num1 at l'
      omega
    · rw [pow_succ]
      norm_num1 at u'
      omega
  simpa only [ord] using And.intro l' u'

theorem dyadic_table (j : Fin 1025) (pos : 0<j.val) :
      (2^36+1)*2^(Nat.log2 (257^j.val)) < 2^36*257^j.val ∧
      2^36*257^j.val < (2^37-1)*2^(Nat.log2 (257^j.val)) := by
  have bound := j.isLt
  by_cases h0 : j.val≤177
  · exact endpoint_block (l:=1) (u:=177) (n:=0) (by omega) (by omega)
      (by decide +kernel) (by decide +kernel)
  by_cases h1 : j.val≤355
  · exact endpoint_block (l:=178) (u:=355) (n:=1) (by omega) (by omega)
      (by decide +kernel) (by decide +kernel)
  by_cases h2 : j.val≤533
  · exact endpoint_block (l:=356) (u:=533) (n:=2) (by omega) (by omega)
      (by decide +kernel) (by decide +kernel)
  by_cases h3 : j.val≤711
  · exact endpoint_block (l:=534) (u:=711) (n:=3) (by omega) (by omega)
      (by decide +kernel) (by decide +kernel)
  by_cases h4 : j.val≤888
  · exact endpoint_block (l:=712) (u:=888) (n:=4) (by omega) (by omega)
      (by decide +kernel) (by decide +kernel)
  exact endpoint_block (l:=889) (u:=1024) (n:=5) (by omega) (by omega)
      (by decide +kernel) (by decide +kernel)

theorem power_small {n : ℕ} (large : 40≤n) :
    0 < 1/(2:ℚ)^n ∧ 1/(2:ℚ)^n ≤ (1/2^36)/16 := by
  refine ⟨by positivity,?_⟩
  have v : (2:ℚ)^40 ≤ 2^n := pow_le_pow_right₀ (by norm_num) large
  calc
    1/(2:ℚ)^n ≤ 1/2^40 := one_div_le_one_div_of_le (by positivity) v
    _ = _ := by norm_num

theorem repeated_small {n : ℕ} (large : 40≤n) :
    0 < 1/(257:ℚ)^n ∧ 1/(257:ℚ)^n ≤ (1/2^36)/16 := by
  refine ⟨by positivity,?_⟩
  calc
    1/(257:ℚ)^n ≤ 1/2^n := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    _ ≤ _ := (power_small large).2

end RepeatedDyadicTransfer

namespace RepeatedSource257
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem ordinary_source {a e F : ℕ} {P : Finset ℕ}
    (hP : ∀ w∈P,w.Prime ∧ w≠2 ∧ w≠257)
    (bal : (2^a+1)*(1+257^e)*(∏w∈P,(w+1))=2^(a+1)*257^e*(∏w∈P,w))
    (divF : F∣1+257^e) (notwo : ¬2∣F) (noz : ¬257∣F) (large : 1<F) :
    Squarefree F ∧ 0 < ∑p∈descendants P F,(p+1).factorization 2 := by
  classical
  have hk : ∀ w : ℕ,w.Prime → w∣257^e → w∈({257}:Finset ℕ) :=
    fun w hw hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hw (by norm_num)).mp
      (hw.dvd_of_dvd_pow hd))
  have pr (w : ℕ) (hw : w∈P) : w.Prime ∧ w≠2 := ⟨(hP w hw).1,(hP w hw).2.1⟩
  obtain ⟨_,_,_,_,_,_,root,_⟩ := facts pr hk bal
  constructor
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q pq hd
    have rd : q∣F := (dvd_mul_right q q).trans hd
    have nz : q≠257 := fun eq => noz (eq ▸ rd)
    exact S_sq pr hk bal pq (fun eq => notwo (eq ▸ rd)) (by simpa using nz)
      ((hd.trans divF).mul_left (2^a+1) |>.mul_right _)
  · obtain ⟨q,pq,rd⟩ := Nat.exists_prime_and_dvd (show F≠1 by omega)
    have nz : q≠257 := fun eq => noz (eq ▸ rd)
    have n2 : q≠2 := fun eq => notwo (eq ▸ rd)
    have qP := root q pq n2 (by simpa using nz) (rd.trans divF)
    have qT : q∈descendants P F := mem_filter.mpr ⟨qP,q,qP,rd,Relation.ReflTransGen.refl⟩
    have od := pq.odd_of_ne_two n2
    have ev : 2∣q+1 := by rcases od with ⟨k,hk⟩; omega
    exact lt_of_lt_of_le (Nat.prime_two.factorization_pos_of_dvd (by omega) ev)
      (single_le_sum (f:=fun p : ℕ => (p+1).factorization 2) (fun _ _ => Nat.zero_le _) qT)

theorem base_identity {t u a e : ℕ} {P : Finset ℕ}
    (hP : ∀ w∈P,w.Prime ∧ w≠2 ∧ w≠257)
    (bal : (2^a+1)*(1+257^e)*(∏w∈P,(w+1))=2^(a+1)*257^e*(∏w∈P,w))
    (ht:0<t) (hu:Odd u) (he:e=t*u) :
    let F := (257^t+1)/2
    let T := descendants P F
    let M := ∏p∈T,((p:ℚ)+1)/(p:ℚ)
    let S := ∑p∈T,(p+1).factorization 2
    let C := ∑p∈T,(p+1).factorization 257
    Squarefree F ∧ 0<S ∧
      (1+1/(257:ℚ)^t)*M*(257:ℚ)^t=2^(S+1)*257^C := by
  classical
  subst e
  obtain ⟨hF,large,notwo,noz,divF⟩ := base_source ht hu
  obtain ⟨sf,pos⟩ := ordinary_source hP bal divF notwo noz large
  refine ⟨sf,pos,?_⟩
  let F := (257^t+1)/2
  let T := descendants P F
  let S := ∑p∈T,(p+1).factorization 2
  let C := ∑p∈T,(p+1).factorization 257
  have castF : (2:ℚ)*F=(257:ℚ)^t+1 := by exact_mod_cast hF
  have fpos : (F:ℚ)≠0 := by exact_mod_cast (show F≠0 by dsimp [F]; omega)
  have bpos : (257:ℚ)^t≠0 := by positivity
  change (1+1/(257:ℚ)^t)*(∏p∈T,((p:ℚ)+1)/(p:ℚ))*(257:ℚ)^t=2^(S+1)*257^C
  rw [euler_mass hP bal divF notwo noz]
  change (1+1/(257:ℚ)^t)*((2:ℚ)^S*257^C/F)*257^t=2^(S+1)*257^C
  rw [pow_succ]
  field_simp
  linear_combination -castF

end RepeatedSource257

namespace RepeatedSource257
open Finset

theorem full_mass {a e : ℕ} {P T : Finset ℕ} (sub:T⊆P)
    (hP : ∀ w∈P,w.Prime ∧ w≠2 ∧ w≠257)
    (bal : (2^a+1)*(1+257^e)*(∏w∈P,(w+1))=2^(a+1)*257^e*(∏w∈P,w)) :
    let M := ∏p∈T,((p:ℚ)+1)/(p:ℚ)
    let N := ∏p∈P\T,((p:ℚ)+1)/(p:ℚ)
    1≤M ∧ 1≤N ∧ M*N*(1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)=2 := by
  classical
  let f (p:ℕ) : ℚ := ((p:ℚ)+1)/(p:ℚ)
  have low (V : Finset ℕ) (vs : V⊆P) : 1 ≤ ∏p∈V,f p := by
    calc
      (1:ℚ) = ∏ _p∈V,(1:ℚ) := by simp
      _ ≤ _ := prod_le_prod (fun _ _ => by norm_num) (fun p hp => by
        have pos : 0<(p:ℚ) := by exact_mod_cast (hP p (vs hp)).1.pos
        change 1 ≤ ((p:ℚ)+1)/(p:ℚ)
        apply (le_div_iff₀ pos).mpr
        linarith)
  refine ⟨low T sub,low (P\T) sdiff_subset,?_⟩
  change (∏p∈T,f p)*(∏p∈P\T,f p)*(1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)=2
  rw [mul_comm (∏p∈T,f p),prod_sdiff sub]
  dsimp [f]
  rw [prod_div_distrib]
  have nz : (∏p∈P,(p:ℚ))≠0 := prod_ne_zero_iff.mpr (fun p hp => by
    exact_mod_cast (hP p hp).1.ne_zero)
  have eq := congrArg (fun n:ℕ => (n:ℚ)) bal
  push_cast at eq
  rw [pow_succ] at eq
  field_simp
  linear_combination eq

end RepeatedSource257

namespace RepeatedSource257
open Finset
open RepeatedDyadicTransfer

private theorem tiny_small {h δ : ℚ} (h1:h≤δ/16) (h2:δ≤1) : h<1 := by linarith

/-- Every odd multiple e of 1024 with dyadic valuation ten gives two complementary
closed forests inside the tested joint mass windows. -/
theorem joint_of_layer_ten {a u : ℕ} {P : Finset ℕ} (ha:40≤a) (hu:Odd u)
    (hP : ∀ w∈P,w.Prime ∧ w≠2 ∧ w≠257)
    (bal : (2^a+1)*(1+257^(1024*u))*(∏w∈P,(w+1))
      =2^(a+1)*257^(1024*u)*(∏w∈P,w)) :
    ∃ T⊆P, (∀p∈P,∀q∈P,q∣p+1 → (p∈T ↔ q∈T)) ∧
    ∃ D : ℕ, 1≤D ∧ D≤1024 ∧
      let R := (257:ℚ)^D / 2^(Nat.log2 (257^D))
      let M := ∏p∈T,((p:ℚ)+1)/(p:ℚ)
      let N := ∏p∈P\T,((p:ℚ)+1)/(p:ℚ)
      2/R-1/2^36<M ∧ M<2/R+1/2^36 ∧ R-1/2^36<N ∧ N<R+1/2^36 := by
  classical
  let t : ℕ := 1024
  let F := (257^t+1)/2
  let T := descendants P F
  let M := ∏p∈T,((p:ℚ)+1)/(p:ℚ)
  let N := ∏p∈P\T,((p:ℚ)+1)/(p:ℚ)
  let S := ∑p∈T,(p+1).factorization 2
  let C := ∑p∈T,(p+1).factorization 257
  let δ : ℚ := 1/2^36
  let x := 1/(2:ℚ)^a
  let y := 1/(257:ℚ)^(t*u)
  let h := 1/(257:ℚ)^t
  have ht : 40≤t := by decide
  have heu : 40≤t*u := by
    have up : 0<u := by rcases hu with ⟨k,hk⟩; omega
    exact ht.trans (Nat.le_mul_of_pos_right t up)
  have rad : 0<δ ∧ δ≤1 := by norm_num [δ]
  have hs : 0<h ∧ h≤δ/16 := repeated_small ht
  have xs : 0<x ∧ x≤δ/16 := power_small ha
  have ys : 0<y ∧ y≤δ/16 := repeated_small heu
  have sub : T⊆P := filter_subset _ _
  obtain ⟨_,_,_,_,dv⟩ := base_source (by decide : 0<t) hu
  refine ⟨T,sub,(fun _ hp _ hq edge => edge_iff hP bal dv hp hq edge),?_⟩
  obtain ⟨_,sp,ident⟩ := base_identity hP bal (by decide : 0<t) hu rfl
  change (1+h)*M*(257:ℚ)^t=2^(S+1)*257^C at ident
  obtain ⟨m1,n1,total⟩ := full_mass sub hP bal
  change 1≤M at m1
  change 1≤N at n1
  change M*N*(1+x)*(1+y)=2 at total
  have mn : 0≤M*N := mul_nonneg (by linarith only [m1]) (by linarith only [n1])
  have mup : M*N≤2 := by
    calc
      _ ≤ M*N*(1+x) := le_mul_of_one_le_right mn (by linarith only [xs.1])
      _ ≤ M*N*(1+x)*(1+y) := le_mul_of_one_le_right (mul_nonneg mn (by linarith only [xs.1])) (by linarith only [ys.1])
      _ = _ := total
  have m2 : M≤2 := (le_mul_of_one_le_right (by linarith only [m1] : 0≤M) n1).trans mup
  have n2 : N≤2 := (le_mul_of_one_le_left (by linarith only [n1] : 0≤N) m1).trans mup
  obtain ⟨ct,balD⟩ := deficit ⟨hs.1,tiny_small hs.2 rad.2⟩ ⟨m1,m2⟩ sp ident
  let D := t-C
  have dlow : 1≤D := by dsimp [D]; omega
  have dhi : D≤1024 := Nat.sub_le _ _
  refine ⟨D,dlow,dhi,?_⟩
  let k := Nat.log2 (257^D)
  let R := (257:ℚ)^D/2^k
  have kp : 0<(2:ℚ)^k := by positivity
  obtain ⟨lo,hi⟩ := dyadic_table ⟨D,by omega⟩ dlow
  change (2^36+1)*2^k<2^36*257^D at lo
  change 2^36*257^D<(2^37-1)*2^k at hi
  have qlo : ((2:ℚ)^36+1)*2^k<2^36*257^D := by exact_mod_cast lo
  have qhi : (2:ℚ)^36*257^D<(2^37-1)*2^k := by
    norm_num1 at hi ⊢
    exact_mod_cast hi
  have band : 1+δ<R ∧ R<2-δ := by
    dsimp [δ,R]
    constructor
    · apply (lt_div_iff₀ kp).mpr
      norm_num1 at qlo ⊢
      linarith only [qlo]
    · apply (div_lt_iff₀ kp).mpr
      norm_num1 at qhi ⊢
      linarith only [qhi]
  have Rmul : R * (2:ℚ)^k=257^D := div_mul_cancel₀ _ kp.ne'
  have eq : ((1+h)*M*R)*(2:ℚ)^k=2^(S+1) := by
    rw [mul_assoc ((1+h)*M),Rmul]
    exact balD
  have pair := (normalize ⟨m1,m2⟩ rad hs band eq).2
  exact windows ⟨m1,m2⟩ ⟨by linarith only [n1],n2⟩ rad hs ⟨xs.1.le,xs.2⟩ ⟨ys.1.le,ys.2⟩
    ⟨by linarith only [band.1,rad.1],by linarith only [band.2,rad.1]⟩ pair total

#print axioms joint_of_layer_ten
end RepeatedSource257

namespace RepeatedSource257
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- Exact finite-census interface at the rational radius 2^-36. -/
def HasLayerTenWindow (P : Finset ℕ) : Prop :=
    ∃ T⊆P, (∀p∈P,∀q∈P,q∣p+1 → (p∈T ↔ q∈T)) ∧
    ∃ D : ℕ, 1≤D ∧ D≤1024 ∧
      let R := (257:ℚ)^D / 2^(Nat.log2 (257^D))
      let M := ∏p∈T,((p:ℚ)+1)/(p:ℚ)
      let N := ∏p∈P\T,((p:ℚ)+1)/(p:ℚ)
      2/R-1/2^36<M ∧ M<2/R+1/2^36 ∧ R-1/2^36<N ∧ N<R+1/2^36

theorem official_layer_ten {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (ha : 40≤n.factorization 2) (hu : Odd u) (e : n.factorization 257=1024*u) :
    HasLayerTenWindow ((n.primeFactors.erase 2).filter (fun p => p∉({257}:Finset ℕ))) := by
  classical
  obtain ⟨pr,_,sq⟩ := (rep 257).mpr rfl
  have zd := (dvd_pow_self 257 two_ne_zero).trans sq
  have simple (r) (hr:r∈n.primeFactors) (r2:r≠2) (r257:r≠257) :
      n.factorization r=1 := by
    have rp := Nat.prime_of_mem_primeFactors hr
    have pos := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra neq
    have d := (rp.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2≤n.factorization r by omega)
    exact r257 ((rep r).mp ⟨rp,r2,d⟩)
  obtain ⟨hp,bal⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨pr,zd,hn.2.ne'⟩)
    (by decide) simple
  rw [e] at bal
  apply joint_of_layer_ten ha hu _ bal
  intro p pp
  exact ⟨(hp p pp).1,(hp p pp).2,by simpa using (mem_filter.mp pp).2⟩

#print axioms official_layer_ten
end RepeatedSource257
