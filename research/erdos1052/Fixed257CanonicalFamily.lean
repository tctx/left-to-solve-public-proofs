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

#print axioms fibre_product
#print axioms euler_mass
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

#print axioms disjoint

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

#print axioms normalized_mass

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

#print axioms mass_gt_one
#print axioms pair_mass_lt_two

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

#print axioms family_charge

end Fixed257CanonicalFibre
