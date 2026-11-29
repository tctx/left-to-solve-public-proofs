import Mathlib.RingTheory.Radical.NatInt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import ActualRadicalCyclotomicEnvelope
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.Divisors

/- Supply facts from the published original-balance reduction. -/
namespace OriginalSupply
open Finset
theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h


end OriginalSupply
open Finset
open OriginalSupply (facts S_sq)

namespace Fixed257CanonicalFibre

/-- Root a fibre at the ordinary primes dividing F and close downwards along
all ordinary prime divisors of each shift. -/
noncomputable def descendants (P : Finset ℕ) (F : ℕ) : Finset ℕ := by
  classical
  exact P.filter (fun p => ∃ r∈P, r∣F ∧
    Relation.ReflTransGen (fun x y => x∈P ∧ y∈P ∧ y∣x+1) r p)

/- The grouping calculation is adapted from Erdos1052MiddleAllocation.grouped
in checker-991.lean; the root set here is the chosen binary subfactor. -/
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
    (divF : F∣2^a+1) (f2 : ¬2∣F) (f257 : ¬257∣F) :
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
  obtain ⟨shift,root,_,_,_,_,_,_⟩ := facts primeP core bal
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
    mul_dvd_mul (dvd_mul_of_dvd_left divF _) (prod_dvd_prod_of_subset T P _ sub)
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
    (divF : F∣2^a+1) (f2 : ¬2∣F) (f257 : ¬257∣F) :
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

private theorem unique_root {α : Type*} {R : α → α → Prop}
    (one : ∀ {x y z}, R x z → R y z → x=y)
    {r s : α} (rseed : ∀ x, ¬ R x r) (sseed : ∀ x, ¬ R x s)
    {p : α} (A : Relation.ReflTransGen R r p) (B : Relation.ReflTransGen R s p) : r=s := by
  induction A with
  | refl =>
    cases B with
    | refl => rfl
    | tail _ edge => exact (rseed _ edge).elim
  | tail _ edge ih =>
    cases B with
    | refl => exact (sseed _ edge).elim
    | tail prev edge' =>
      obtain rfl := one edge edge'
      exact ih prev

/-- Coprime factors of the binary seed give genuinely disjoint canonical
fibres: an ordinary vertex has a unique parent, and a binary root has none. -/
theorem disjoint {a e F G : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (dF : F∣2^a+1) (dG : G∣2^a+1) (cop : Nat.Coprime F G) :
    Disjoint (descendants P F) (descendants P G) := by
  classical
  let R := fun x y : ℕ => x∈P ∧ y∈P ∧ y∣x+1
  have hz : Nat.Prime 257 := by norm_num
  have core (q : ℕ) (hq : q.Prime) (hd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  have primeP (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 := ⟨(hP p hp).1,(hP p hp).2.1⟩
  have excl {p : ℕ} (hp : p∈P) : p∉({257}:Finset ℕ) := by simpa using (hP p hp).2.2
  obtain ⟨_,_,owned,noParent,_,_,_,_⟩ := facts primeP core bal
  have one {x y z : ℕ} (X : R x z) (Y : R y z) : x=y :=
    owned z (hP z X.2.1).1 (hP z X.2.1).2.1 (excl X.2.1) x X.1 y Y.1 X.2.2 Y.2.2
  have noroot {r : ℕ} (inP : r∈P) (root : r∣2^a+1) (x : ℕ) (edge : R x r) : False :=
    noParent r (hP r inP).1 (hP r inP).2.1 (excl inP) root x edge.1 edge.2.2
  apply Finset.disjoint_left.mpr
  intro p hF hG
  obtain ⟨_,r,hr,rf,pathF⟩ := Finset.mem_filter.mp hF
  obtain ⟨_,s,hs,sg,pathG⟩ := Finset.mem_filter.mp hG
  have same : r=s := unique_root (R:=R) one (noroot hr (rf.trans dF))
    (noroot hs (sg.trans dG)) pathF pathG
  subst s
  have common := Nat.dvd_gcd rf sg
  rw [cop.gcd_eq_one] at common
  exact (hP r hr).1.not_dvd_one common


/-- Normalize a binary root factor by the chosen dyadic degree D. -/
theorem normalized_mass {a e F : ℕ} {P : Finset ℕ} (D : ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (divF : F∣2^a+1) (f2 : ¬2∣F) (f257 : ¬257∣F) :
    let T := descendants P F
    let C := ∑p∈T,(p+1).factorization 257
    ∃ b : ℤ, (∏p∈T,((p:ℚ)+1)/(p:ℚ)) =
      (2:ℚ)^b*(257/256:ℚ)^C/((F:ℚ)/2^D) := by
  let T := descendants P F
  let S := ∑p∈T,(p+1).factorization 2
  let C := ∑p∈T,(p+1).factorization 257
  refine ⟨((S+8*C:ℕ):ℤ)-(D:ℤ), ?_⟩
  have mass := euler_mass hP bal divF f2 f257
  change (∏p∈T,((p:ℚ)+1)/(p:ℚ)) = (2:ℚ)^(((S+8*C:ℕ):ℤ)-(D:ℤ))*(257/256:ℚ)^C/((F:ℚ)/2^D)
  change (∏p∈T,((p:ℚ)+1)/(p:ℚ)) = (2:ℚ)^S*257^C/F at mass
  rw [mass,zpow_natCast_sub_natCast₀ (by norm_num : (2:ℚ)≠0),pow_add,pow_mul,
    show (2:ℚ)^8=256 by norm_num,div_pow]
  field_simp


private def factor (p : ℕ) : ℚ := ((p:ℚ)+1)/p

private theorem factor_gt {p : ℕ} (hp : p.Prime) : 1 < factor p := by
  have pos : (0:ℚ) < p := by exact_mod_cast hp.pos
  change 1 < ((p:ℚ)+1)/p
  rw [lt_div_iff₀ pos]
  linarith

theorem mass_gt_one {a e F : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (divF : F∣2^a+1) (f2 : ¬2∣F) (f257 : ¬257∣F) (nontrivial : 1<F) :
    1 < ∏p∈descendants P F, ((p:ℚ)+1)/(p:ℚ) := by
  classical
  let T := descendants P F
  have sub : T⊆P := Finset.filter_subset _ _
  have nonempty : T.Nonempty := by
    by_contra! h
    have eq := fibre_product hP bal divF f2 f257
    change T=∅ at h
    change F*(∏p∈T,(p+1)) =
      2^(∑p∈T,(p+1).factorization 2) * 257^(∑p∈T,(p+1).factorization 257) * ∏p∈T,p at eq
    simp [h] at eq
    omega
  obtain ⟨q,hq⟩ := nonempty
  have unit : ∀p∈T, 1<factor p := fun p hp => factor_gt (hP p (sub hp)).1
  have cmp := Finset.prod_le_prod_of_subset_of_one_le (f:=factor) (singleton_subset_iff.mpr hq)
    (fun p _ => by unfold factor; positivity) (fun p hp _ => (unit p hp).le)
  rw [Finset.prod_singleton] at cmp
  exact (unit q hq).trans_le cmp

private theorem full_mass {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P,p.Prime)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    ∏p∈P,factor p < 2 := by
  let A : ℚ := (2:ℚ)^a
  let C : ℚ := (257:ℚ)^e
  have Ecast : (A+1)*(1+C)*(∏p∈P,((p:ℚ)+1)) = 2*A*C*(∏p∈P,(p:ℚ)) := by
    simpa only [A,C,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_prod,pow_succ',mul_assoc] using congrArg (fun z : ℕ => (z:ℚ)) E
  have hPnz : ∏p∈P,(p:ℚ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (hP p hp).ne_zero
  have hA : 0<A := by dsimp [A]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  have hc : 0 < (A+1)*(1+C) := by positivity
  have weighted : (A+1)*(1+C)*(∏p∈P,factor p) = 2*A*C := by
    simp only [factor,Finset.prod_div_distrib]
    rw [← mul_div_assoc, div_eq_iff hPnz]
    exact Ecast
  apply (mul_lt_mul_iff_left₀ hc).mp
  rw [mul_comm (∏ p∈P, factor p), weighted]
  nlinarith

theorem pair_mass_lt_two {a e F G : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (dF : F∣2^a+1) (dG : G∣2^a+1) (cop : Nat.Coprime F G) :
    (∏p∈descendants P F,((p:ℚ)+1)/(p:ℚ)) * (∏p∈descendants P G,((p:ℚ)+1)/(p:ℚ)) < 2 := by
  classical
  change (∏p∈descendants P F,factor p) * (∏p∈descendants P G,factor p) < 2
  rw [← Finset.prod_union (disjoint hP bal dF dG cop)]
  have sub : descendants P F ∪ descendants P G ⊆ P :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have cmp := Finset.prod_le_prod_of_subset_of_one_le (f:=factor) sub
    (fun p _ => by unfold factor; positivity)
    (fun p hp _ => (factor_gt (hP p hp).1).le)
  exact cmp.trans_lt (full_mass (fun p hp => (hP p hp).1) bal)


/-- All ordinary shifts together spend exactly the repeat exponent less the seed charge. -/
theorem all_charge {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (he : 0<e) (seed : (2^a+1).factorization 257=1) :
    1+∑p∈P,(p+1).factorization 257=e := by
  have nz : ¬257∣1+257^e := by
    rw [add_comm,Nat.dvd_add_right (dvd_pow_self 257 he.ne')]
    decide
  have hprod : ∏p∈P,(p+1) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hplain : ∏p∈P,p ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  have no : 257∉P := fun hp => (hP 257 hp).2.2 rfl
  have eq := congrArg (fun z : ℕ => z.factorization 257) bal
  change ((2^a+1)*(1+257^e)*(∏p∈P,(p+1))).factorization 257 =
    (2^(a+1)*257^e*(∏p∈P,p)).factorization 257 at eq
  rw [Nat.factorization_mul (by positivity : (2^a+1)*(1+257^e)≠0) hprod,Finsupp.add_apply,
    Nat.factorization_mul (by positivity : 2^a+1≠0) (by positivity : 1+257^e≠0),Finsupp.add_apply,
    seed,Nat.factorization_eq_zero_of_not_dvd nz,Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
    Nat.factorization_mul (by positivity : 2^(a+1)*257^e≠0) hplain,Finsupp.add_apply,
    Nat.factorization_mul (by positivity : 2^(a+1)≠0) (by positivity : 257^e≠0),Finsupp.add_apply,
    fact_pow_apply Nat.prime_two,fact_pow_apply (by norm_num : Nat.Prime 257),
    fact_prod_primes (fun p hp => (hP p hp).1) 257,if_neg no] at eq
  simpa using eq

/-- Any finite family of pairwise coprime divisorial subfactors spends no
more than the ordinary shifts in total, even when some factors equal one. -/
theorem family_charge {a e : ℕ} {P I : Finset ℕ} (F : ℕ → ℕ)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (he : 0<e) (seed : (2^a+1).factorization 257=1)
    (dF : ∀ i∈I,F i∣2^a+1) (cp : ∀ i∈I, ∀ j∈I,i≠j → Nat.Coprime (F i) (F j)) :
    1+(∑i∈I, ∑p∈descendants P (F i),(p+1).factorization 257) ≤ e := by
  classical
  have dj : (I : Set ℕ).PairwiseDisjoint (fun i => descendants P (F i)) :=
    fun i hi j hj ne => disjoint hP bal (dF i hi) (dF j hj) (cp i hi j hj ne)
  have sub : (I.biUnion (fun i => descendants P (F i))) ⊆ P := by
    intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.filter_subset _ _) hi
  rw [← Finset.sum_biUnion dj]
  have cmp := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p+1).factorization 257)
    sub (fun _ _ _ => Nat.zero_le _)
  have total := all_charge hP bal he seed
  omega


end Fixed257CanonicalFibre

namespace Fixed257FibreChargeCount
open Finset

/-- A prime-index fibre cannot spend precisely one charge if its mass is below 257/256. -/
theorem compensate {γ M : ℚ} {b : ℤ} {C : ℕ} (positive : 0<C)
    (glo : 256/257 < γ) (ghi : γ<1) (lo : 1<M) (hi : M<257/256)
    (eq : M=(2:ℚ)^b*(257/256)^C/γ) : 2≤C := by
  by_contra! h
  have one : C=1 := by omega
  rw [one,pow_one] at eq
  have gp : 0<γ := by linarith
  have cross := (eq_div_iff (ne_of_gt gp)).mp eq
  by_cases bh : 0≤b
  · have hpow : (1:ℚ)≤2^b := one_le_zpow₀ (by norm_num) bh
    have hmul := mul_lt_mul_of_pos_left ghi (by linarith : 0<M)
    linarith
  · have hpow := zpow_le_zpow_right₀ (a:=(2:ℚ)) (by norm_num) (show b≤-1 by omega)
    norm_num at hpow
    have hmul := mul_lt_mul_of_pos_right lo gp
    linarith

/-- One uncharged fibre leaves strictly less than 257/256 Euler mass for any other fibre. -/
theorem small_other {U M : ℚ} (high : 2/(257/256:ℚ)<U) (pair : U*M≤2) :
    M<257/256 := by
  by_contra! h
  have up : 0<U := by linarith
  have := mul_le_mul_of_nonneg_left h up.le
  linarith

/-- A unique empty charge is paid for by any one fibre with at least two
charges. All other fibres contribute at least one. -/
theorem count {F : Finset ℕ} {C : ℕ → ℕ}
    (unique : ∀ z∈F, ∀ y∈F, C z=0 → C y=0 → z=y)
    (extra : ∀ z∈F, C z=0 → ∃ q∈F, 2≤C q) : F.card≤∑ d∈F,C d := by
  have positive_count (S : Finset ℕ) (h : ∀ d∈S, 1≤C d) : S.card≤∑d∈S,C d := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum h
  by_cases zero : ∃ z∈F, C z=0
  · obtain ⟨z,hz,cz⟩ := zero
    obtain ⟨q,hq,cq⟩ := extra z hz cz
    have qz : q≠z := by rintro rfl; omega
    have qe : q∈F.erase z := mem_erase.mpr ⟨qz,hq⟩
    have rem := positive_count ((F.erase z).erase q) (by
      intro d hd
      obtain ⟨dz,hF⟩ := mem_erase.mp (mem_erase.mp hd).2
      by_contra! h
      exact dz (unique d hF z hz (by omega) cz))
    have cards₁ := Finset.card_erase_add_one hz
    have cards₂ := Finset.card_erase_add_one qe
    have sums₁ := Finset.sum_erase_add _ C hz
    have sums₂ := Finset.sum_erase_add _ C qe
    omega
  · exact positive_count F (fun d hd => Nat.one_le_iff_ne_zero.mpr (fun hc => zero ⟨d,hd,hc⟩))

/-- The seed consumes one copy of 257. Nontrivial divisors index the remaining
fibres; pairwise Euler bounds force unique zero and prime-index compensation. -/
theorem divisor_count {m e : ℕ} (hm : m≠0) (C : ℕ → ℕ) (M γ : ℕ → ℚ)
    (budget : 1+∑ d∈m.divisors.erase 1, C d ≤ e)
    (empty_mass : ∀ d∈m.divisors.erase 1, C d=0 → 2/(257/256:ℚ) < M d)
    (pair : ∀ d∈m.divisors.erase 1, ∀ r∈m.divisors.erase 1, d≠r → M d*M r≤2)
    (prime : ∀ r∈m.divisors.erase 1, r.Prime → 0<C r ∧ 256/257<γ r ∧ γ r<1 ∧
      1<M r ∧ ∃ b : ℤ, M r=(2:ℚ)^b*(257/256)^(C r)/γ r) : m.divisors.card≤e := by
  let F := m.divisors.erase 1
  have small (z) (hz : z∈F) (cz : C z=0) (r) (hr : r∈F) (ne : z≠r) :
      M r<257/256 := small_other (empty_mass z hz cz) (pair z hz r hr ne)
  have index := count (F:=F) (C:=C) (by
    intro z hz y hy cz cy
    by_contra ne
    have a := small z hz cz y hy ne
    have b := empty_mass y hy cy
    linarith) (by
    intro z hz cz
    have m1 : m≠1 := by rintro rfl; simp [F] at hz
    obtain ⟨r,rp,rm⟩ := Nat.exists_prime_and_dvd m1
    have hr : r∈F := mem_erase.mpr ⟨rp.ne_one,Nat.mem_divisors.mpr ⟨rm,hm⟩⟩
    obtain ⟨cp,glo,ghi,lo,b,eq⟩ := prime r hr rp
    have ne : z≠r := by rintro rfl; omega
    exact ⟨r,hr,compensate cp glo ghi lo (small z hz cz r hr ne) eq⟩)
  have card : F.card+1=m.divisors.card := Finset.card_erase_add_one (Nat.one_mem_divisors.mpr hm)
  change 1+∑d∈F,C d ≤ e at budget
  omega

/-- Actual finite disjoint charge labels supply the seed-plus-fibres budget. -/
theorem disjoint_budget (F pool : Finset ℕ) (seed : ℕ) (hs : seed∈pool)
    (credits : ℕ → Finset ℕ) (disj : (F : Set ℕ).PairwiseDisjoint credits)
    (available : ∀ d∈F, credits d ⊆ pool.erase seed) :
    1+∑d∈F,(credits d).card ≤ pool.card := by
  have sub : F.biUnion credits ⊆ pool.erase seed := by
    intro i hi
    obtain ⟨d,hd,hdi⟩ := mem_biUnion.mp hi
    exact available d hd hdi
  have total := Finset.card_le_card sub
  rw [Finset.card_biUnion disj] at total
  have slots := Finset.card_erase_add_one hs
  omega

/-- An uncharged positive-even-support fibre has γ>1. The integer binary
exponent must then be positive, forcing Euler mass above 2/(257/256). -/
theorem high_zero {γ M : ℚ} {b : ℤ} (glo : 1<γ) (ghi : γ<257/256)
    (lo : 1<M) (eq : M=(2:ℚ)^b/γ) : 2/(257/256:ℚ)<M := by
  have gp : 0<γ := by linarith
  have cross := (eq_div_iff gp.ne').mp eq
  have gain := mul_lt_mul_of_pos_right lo gp
  have bi : 1≤b := by
    by_contra! h
    have p := zpow_le_zpow_right₀ (a:=(2:ℚ)) (by norm_num) (show b≤0 by omega)
    rw [zpow_zero] at p
    linarith
  have p := zpow_le_zpow_right₀ (a:=(2:ℚ)) (by norm_num) bi
  rw [zpow_one] at p
  have upper := mul_lt_mul_of_pos_left ghi (by linarith : 0<M)
  linarith

end Fixed257FibreChargeCount

namespace Fixed257ActualDivisorCount
open Finset BinaryFibreFactorization Fixed257CanonicalFibre

noncomputable def vertices (P : Finset ℕ) (d : ℕ) := descendants P (fibre 256 d)
noncomputable def charge (P : Finset ℕ) (d : ℕ) : ℕ :=
  ∑p∈vertices P d,(p+1).factorization 257
noncomputable def mass (P : Finset ℕ) (d : ℕ) : ℚ :=
  ∏p∈vertices P d, ((p:ℚ)+1)/(p:ℚ)
noncomputable def gamma (d : ℕ) : ℚ := (fibre 256 d : ℚ)/(256:ℚ)^d.totient

private theorem binary_eq (m : ℕ) : 2^(8*m)+1=256^m+1 := by
  rw [pow_mul]
  rfl

private theorem no_two {m : ℕ} (odd : Odd m) : ¬2∣2^(8*m)+1 := by
  have pos := odd.pos
  rw [Nat.dvd_add_right (dvd_pow_self 2 (by omega : 8*m≠0))]
  decide

/-- Ordinary seed factors are simple by the original supply balance.
The stated valuation accounts for the one remaining exceptional odd prime. -/
theorem seed_squarefree {m e : ℕ} {P : Finset ℕ} (odd : Odd m)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (seed : (2^(8*m)+1).factorization 257=1) : Squarefree (256^m+1) := by
  have hz : Nat.Prime 257 := by norm_num
  have core (q : ℕ) (hq : q.Prime) (hd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  have simple (p : ℕ) (hp : p∈P) := And.intro (hP p hp).1 (hP p hp).2.1
  obtain ⟨_,_,_,_,sq,_,_,_⟩ := OriginalSupply.facts simple core bal
  rw [←binary_eq]
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  by_cases two : p=2
  · subst p
    exact no_two odd ((dvd_mul_right 2 2).trans hd)
  by_cases exceptional : p=257
  · subst p
    have hpow : 257^2 ∣ 2^(8*m)+1 := by simpa [pow_two] using hd
    have val := (hz.pow_dvd_iff_le_factorization (by positivity : 2^(8*m)+1≠0)).mp hpow
    omega
  exact sq p hp two (by simpa using exceptional) hd

/-- For a prime index the normalized factor is determined by the geometric
sum identity. Both strict endpoints follow already at the smallest odd prime. -/
theorem prime_gamma {r : ℕ} (rp : r.Prime) (odd : Odd r) : 256/257<gamma r ∧ gamma r<1 := by
  have h := binary_seed odd
  rw [rp.divisors,Finset.prod_pair rp.ne_one.symm,fibre_one (by decide : 1<256)] at h
  have eq := congrArg (fun z : ℕ => (z:ℚ)) h
  push_cast at eq
  let X : ℚ := 256^(r-1)
  have deg : r=(r-1)+1 := by have := rp.two_le; omega
  have exponent : (256:ℚ)^r=256*X := by
    calc
      _ = (256:ℚ)^((r-1)+1) := congrArg (fun t : ℕ => (256:ℚ)^t) deg
      _ = _ := pow_succ' ..
  have high : (1:ℚ)<X := one_lt_pow₀ (by norm_num) (by have := rp.two_le; omega)
  change (256:ℚ)^r+1=257*(fibre 256 r:ℚ) at eq
  rw [exponent] at eq
  simp only [gamma,Nat.totient_prime rp]
  change 256/257 < (fibre 256 r:ℚ)/X ∧ (fibre 256 r:ℚ)/X < 1
  constructor
  · apply (lt_div_iff₀ (by linarith : 0<X)).mpr
    linarith
  · apply (div_lt_iff₀ (by linarith : 0<X)).mpr
    linarith

/-- Every input except the two sign-specific analytic estimates below follows
from the original balance. The hypotheses concern actual cyclotomic values
and the actual canonical descendants of their prime factors. -/
theorem tau_le {m e : ℕ} {P : Finset ℕ} (odd : Odd m) (he : 0<e)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (seed : (2^(8*m)+1).factorization 257=1)
    (odd_pays : ∀d∈m.divisors.erase 1, gamma d≤1 → 0<charge P d)
    (even_upper : ∀d∈m.divisors.erase 1, charge P d=0 → 1<gamma d → gamma d<257/256) :
    m.divisors.card≤e := by
  let I := m.divisors.erase 1
  let F := fibre 256
  have sf := seed_squarefree odd hP bal seed
  have fd (d : ℕ) (hd : d∈I) : F d∣2^(8*m)+1 := by
    rw [binary_eq,binary_seed odd]
    exact Finset.dvd_prod_of_mem F (Finset.mem_of_mem_erase hd)
  have cp (i : ℕ) (hi : i∈I) (j : ℕ) (hj : j∈I) (ne : i≠j) : Nat.Coprime (F i) (F j) :=
    coprime_fibres (by decide) odd sf (mem_of_mem_erase hi) (mem_of_mem_erase hj) ne
  have f2 (d : ℕ) (hd : d∈I) : ¬2∣F d := fun h => no_two odd (h.trans (fd d hd))
  have f257 (d : ℕ) (hd : d∈I) : ¬257∣F d := by
    have co := coprime_fibres (by decide : 1<256) odd sf (mem_of_mem_erase hd)
      (Nat.one_mem_divisors.mpr odd.pos.ne') (ne_of_mem_erase hd)
    rw [fibre_one (by decide : 1<256)] at co
    exact (by norm_num : Nat.Prime 257).coprime_iff_not_dvd.mp co.symm
  have large (d : ℕ) (hd : d∈I) : 1 < mass P d :=
    mass_gt_one hP bal (fd d hd) (f2 d hd) (f257 d hd)
      (one_lt_fibre (by decide) (Nat.pos_of_mem_divisors (mem_of_mem_erase hd)))
  have form (d : ℕ) (hd : d∈I) :
      ∃ b : ℤ, mass P d=(2:ℚ)^b*(257/256:ℚ)^(charge P d)/gamma d := by
    obtain ⟨b,eq⟩ := normalized_mass (8*d.totient) hP bal (fd d hd) (f2 d hd) (f257 d hd)
    refine ⟨b,?_⟩
    change mass P d=(2:ℚ)^b*(257/256:ℚ)^(charge P d)/((F d:ℚ)/(2:ℚ)^(8*d.totient)) at eq
    rw [pow_mul,show (2:ℚ)^8=256 by norm_num] at eq
    exact eq
  apply Fixed257FibreChargeCount.divisor_count odd.pos.ne' (charge P) (mass P) gamma
  · exact family_charge F hP bal he seed fd cp
  · intro d hd zero
    have above : 1<gamma d := by
      by_contra! h
      have := odd_pays d hd h
      omega
    obtain ⟨b,eq⟩ := form d hd
    rw [zero,pow_zero,mul_one] at eq
    exact Fixed257FibreChargeCount.high_zero above (even_upper d hd zero above) (large d hd) eq
  · intro d hd r hr ne
    exact (pair_mass_lt_two hP bal (fd d hd) (fd r hr) (cp d hd r hr ne)).le
  · intro r hr rp
    have g := prime_gamma rp (Odd.of_dvd_nat odd (Nat.dvd_of_mem_divisors (mem_of_mem_erase hr)))
    exact ⟨odd_pays r hr g.2.le,g.1,g.2,large r hr,form r hr⟩

#print axioms seed_squarefree
#print axioms prime_gamma
#print axioms tau_le
end Fixed257ActualDivisorCount

namespace Fixed257ActualDivisorCount
open Finset
/-- A multiple of three in the odd binary exponent forces 97, whose shift
has a repeated ordinary factor 7. -/
theorem no_three {m e : ℕ} {P : Finset ℕ} (odd : Odd m)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p)) : ¬3∣m := by
  rintro ⟨k,hk⟩
  have kd : k∣m := hk ▸ dvd_mul_left k 3
  have ok := Odd.of_dvd_nat odd kd
  have dk : (256^3+1 : ℕ) ∣ (256^3)^k+1 := by
    simpa only [one_pow] using ok.nat_add_dvd_pow_add_pow (256^3) 1
  have d97 := (show 97∣(256^3+1:ℕ) by decide).trans dk
  rw [←pow_mul,←hk,←binary_eq] at d97
  have hz : Nat.Prime 257 := by norm_num
  have core (q : ℕ) (hq : q.Prime) (hd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  have primeP (p : ℕ) (hp : p∈P) := And.intro (hP p hp).1 (hP p hp).2.1
  obtain ⟨_,root,_,_,_,noSq,_,_⟩ := OriginalSupply.facts primeP core bal
  have h97 := root 97 (by norm_num) (by decide) (by decide) d97
  exact noSq 7 (by norm_num) (by decide) (by decide) 97 h97 (by decide)

#print axioms no_three
end Fixed257ActualDivisorCount

namespace Fixed257ActualDivisorCount
open Finset ArithmeticFunction UniqueFactorizationMonoid

/-- Count using only the two Möbius signs, uniformly for nonsquarefree d
through its radical. The prime-index gamma inequalities are internal. -/
theorem tau_from_signs {m e : ℕ} {P : Finset ℕ} (odd : Odd m) (he : 0<e)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (seed : (2^(8*m)+1).factorization 257=1)
    (odd_pays : ∀d∈m.divisors.erase 1, moebius (radical d) = -1 → 0<charge P d)
    (even_mass : ∀d∈m.divisors.erase 1, moebius (radical d) = 1 → 1<gamma d ∧ gamma d<257/256) :
    m.divisors.card≤e := by
  have sign (d : ℕ) : moebius (radical d) = 1 ∨ moebius (radical d) = -1 := by
    have nz := moebius_ne_zero_iff_squarefree.mpr (squarefree_radical (a:=d))
    rcases moebius_ne_zero_iff_eq_or.mp nz with a|a <;> omega
  apply tau_le odd he hP bal seed
  · intro d hd small
    rcases sign d with a|a
    · exact ((not_lt_of_ge small) (even_mass d hd a).1).elim
    · exact odd_pays d hd a
  · intro d hd zero _
    rcases sign d with a|a
    · exact (even_mass d hd a).2
    · have := odd_pays d hd a
      omega

#print axioms tau_from_signs
end Fixed257ActualDivisorCount

namespace Fixed257ActualDivisorCount
open Finset

/-- Every nontrivial divisor label has smallest prime at least five. -/
theorem label_minFac {m e d : ℕ} {P : Finset ℕ} (odd : Odd m)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (hd : d∈m.divisors.erase 1) : 5≤d.minFac := by
  have dp := Nat.minFac_prime (ne_of_mem_erase hd)
  have low := dp.two_le
  have dm := Nat.dvd_of_mem_divisors (mem_of_mem_erase hd)
  have pm := (Nat.minFac_dvd d).trans dm
  have par := Odd.of_dvd_nat odd pm
  obtain ⟨k,hk⟩ := par
  have ne : d.minFac≠3 := fun eq => no_three odd hP bal (eq ▸ pm)
  omega

#print axioms label_minFac
end Fixed257ActualDivisorCount

namespace Fixed257ActualDivisorCount
open Finset BinaryFibreFactorization Fixed257CanonicalFibre

/-- A nontrivial actual fibre has Euler mass in (1,2) and its normalized
integer-power law. These are the inputs needed by the odd-sign obstruction. -/
theorem actual_local {m e d : ℕ} {P : Finset ℕ} (odd : Odd m)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (seed : (2^(8*m)+1).factorization 257=1) (hd : d∈m.divisors.erase 1) :
    1<mass P d ∧ mass P d<2 ∧ ∃ b : ℤ,
      mass P d=(2:ℚ)^b*(257/256:ℚ)^(charge P d)/gamma d := by
  classical
  have dm := mem_of_mem_erase hd
  let F := fibre 256 d
  have div : F∣2^(8*m)+1 := by
    rw [binary_eq,binary_seed odd]
    exact Finset.dvd_prod_of_mem _ dm
  have c := coprime_fibres (by decide : 1<256) odd (seed_squarefree odd hP bal seed)
    dm (Nat.one_mem_divisors.mpr odd.pos.ne') (ne_of_mem_erase hd)
  rw [fibre_one (by decide : 1<256)] at c
  have nz : ¬257∣F := (by norm_num : Nat.Prime 257).coprime_iff_not_dvd.mp c.symm
  have two : ¬2∣F := fun h => no_two odd (h.trans div)
  have large := mass_gt_one hP bal div two nz (one_lt_fibre (by decide) (Nat.pos_of_mem_divisors dm))
  have unit : descendants P 1=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨_,r,hr,rd,_⟩ := mem_filter.mp hp
    exact (hP r hr).1.not_dvd_one rd
  have pair := pair_mass_lt_two (F:=F) (G:=1) hP bal div (one_dvd _) (Nat.coprime_one_right _)
  rw [unit,prod_empty,mul_one] at pair
  obtain ⟨b,eq⟩ := normalized_mass (8*d.totient) hP bal div two nz
  refine ⟨large,pair,b,?_⟩
  change mass P d=(2:ℚ)^b*(257/256:ℚ)^(charge P d)/((F:ℚ)/(2:ℚ)^(8*d.totient)) at eq
  rw [pow_mul,show (2:ℚ)^8=256 by norm_num] at eq
  exact eq

/-- On an uncharged odd-sign fibre, the dyadic multiplier equals one. -/
theorem no_dyadic_gap {M g : ℚ} {b : ℤ} (large : 1<M) (small : M<2)
    (lo : 1/2<g) (hi : g<1) (eq : M=(2:ℚ)^b/g) : M=g⁻¹ := by
  have gp : 0<g := by linarith
  have mp : 0<M := by linarith
  have cross := (eq_div_iff gp.ne').mp eq
  have a := mul_lt_mul_of_pos_left hi mp
  have h := mul_lt_mul_of_pos_right large gp
  have bzero : b=0 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with neg|pos
    · have p := zpow_le_zpow_right₀ (a:=(2:ℚ)) (by norm_num) (show b≤-1 by omega)
      norm_num at p
      linarith
    · have p := zpow_le_zpow_right₀ (a:=(2:ℚ)) (by norm_num) (show 1≤b by omega)
      rw [zpow_one] at p
      linarith
  simpa [bzero,one_div] using eq

#print axioms actual_local
#print axioms no_dyadic_gap
end Fixed257ActualDivisorCount

namespace Fixed257ActualDivisorCount
open Finset ArithmeticFunction UniqueFactorizationMonoid

/-- Every step of the divisor-count bound except the odd-support uncharged
forest obstruction, stated on the true canonical cyclotomic fibres. -/
theorem tau_of_odd_obstruction {m e : ℕ} {P : Finset ℕ} (odd : Odd m) (he : 0<e)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (seed : (2^(8*m)+1).factorization 257=1)
    (odd_pays : ∀d∈m.divisors.erase 1, moebius (radical d) = -1 → 0<charge P d) :
    m.divisors.card≤e := by
  apply tau_from_signs odd he hP bal seed odd_pays
  intro d hd sign
  obtain ⟨ne,member⟩ := Finset.mem_erase.mp hd
  have positive := Nat.pos_of_mem_divisors member
  have envelope := FibreEnvelope.actual_radical_sign (b:=256) (by decide)
    (Odd.of_dvd_nat odd (Nat.dvd_of_mem_divisors member)) (by omega : 1<d)
    (label_minFac odd hP bal hd)
  exact ⟨envelope.2.1 sign,envelope.2.2⟩

#print axioms tau_of_odd_obstruction
end Fixed257ActualDivisorCount

namespace Fixed257ActualDivisorCount
open Finset ArithmeticFunction UniqueFactorizationMonoid BinaryFibreFactorization

/-- With zero charge the actual odd-sign forest mass equals the inverse
normalized cyclotomic value, throughout its full geometric obstruction window. -/
theorem uncharged_odd_window {m e d : ℕ} {P : Finset ℕ} (odd : Odd m)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (seed : (2^(8*m)+1).factorization 257=1) (hd : d∈m.divisors.erase 1)
    (neg : moebius (radical d) = -1) (zero : charge P d=0) :
    let X := 256^(d/radical d)
    let y : ℚ := 1/(X:ℕ)
    1+y-3*y^5≤mass P d ∧ mass P d<1+y := by
  let X : ℕ := 256^(d/radical d)
  let y : ℚ := 1/(X:ℚ)
  have ne := ne_of_mem_erase hd
  have mem := mem_of_mem_erase hd
  have pos := Nat.pos_of_mem_divisors mem
  have large : 1<d := by omega
  have od := Odd.of_dvd_nat odd (Nat.dvd_of_mem_divisors mem)
  have five := label_minFac odd hP bal hd
  have window : 1+y-3*y^5≤(gamma d)⁻¹ ∧ (gamma d)⁻¹<1+y :=
    (FibreEnvelope.actual_radical_envelope (b:=256) (by decide) od large five).1 neg
  have below : gamma d<1 :=
    (FibreEnvelope.actual_radical_sign (b:=256) (by decide) od large five).1 neg
  obtain ⟨ml,mh,b,eq⟩ := actual_local odd hP bal seed hd
  rw [zero,pow_zero,mul_one] at eq
  have gt := one_lt_fibre (by decide : 1<256) pos
  have num : (0:ℚ)<(fibre 256 d:ℚ) := by exact_mod_cast (Nat.zero_lt_one.trans gt)
  have gp : 0<gamma d := div_pos num (pow_pos (by norm_num : (0:ℚ)<256) _)
  have Xpos : 0<X := by dsimp [X]; positivity
  have y1 : y≤1 := by
    apply (div_le_iff₀ (by exact_mod_cast Xpos : 0<(X:ℚ))).mpr
    simpa using (by exact_mod_cast Xpos : (1:ℚ)≤X)
  have h : 1/gamma d < 2 := by rw [one_div]; linarith [window.2]
  have lower := (div_lt_iff₀ gp).mp h
  have actual := no_dyadic_gap ml mh (by linarith) below eq
  change 1+y-3*y^5 ≤ mass P d ∧ mass P d < 1+y
  rwa [actual]

#print axioms uncharged_odd_window
end Fixed257ActualDivisorCount
