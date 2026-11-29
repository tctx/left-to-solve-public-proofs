import Mathlib
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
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
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factors
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Primorial

/-! Supplies from the published original-balance reduction (checker-991) and
Fixed257ActualDivisorCount; merged here for a standalone Mathlib replay. -/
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


end Fixed257CanonicalFibre

/-! A bounded odd-prime divisor recurs periodically among the binary
prefixes of the rational number 1/M. Far above the origin this forces
a break in every unary segment, independently of the primes on the segment. -/
namespace CeilingUnaryBlock

/-- For odd M>1 this is the ceiling of 2^h/M. -/
def binaryCeil (M h : ℕ) := 2^h / M + 1

theorem small_odd_divisor {M : ℕ} (large : 1<M) :
    ∃ h q : ℕ, q.Prime ∧ q≠2 ∧ q≤2*M ∧ q∣binaryCeil M h := by
  let h := Nat.clog 2 (M*M)
  have Ms : 1<M*M := by nlinarith
  have hp : 0<h := Nat.clog_pos (by decide) Ms
  have lower : M*M ≤ 2^h := Nat.le_pow_clog (by decide) _
  have prev : 2^h.pred < M*M := Nat.pow_pred_clog_lt_self (by decide) Ms
  have upper : 2^h < 2*M*M := by
    have id : h = h.pred+1 := (Nat.succ_pred_eq_of_pos hp).symm
    calc
      2^h = 2^h.pred*2 := by conv_lhs => rw [id,pow_succ]
      _ < _ := by nlinarith
  let C := binaryCeil M h
  have cLow : M<C := by
    change M<2^h / M+1
    have := (Nat.le_div_iff_mul_le (by omega : 0<M)).mpr lower
    omega
  have cHigh : C≤2*M := by
    change 2^h/M+1≤2*M
    have := (Nat.div_lt_iff_lt_mul (by omega : 0<M)).mpr upper
    omega
  have c_le_x : C≤2^h := by
    exact Nat.div_lt_self (pow_pos (by decide) _) large
  have notPow (u : ℕ) : C≠2^u := by
    intro eq
    have exp : u≤h := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (eq ▸ c_le_x)
    have dx : C∣2^h := eq ▸ pow_dvd_pow 2 exp
    have pos : 2^h<M*C := Nat.lt_mul_div_succ _ (by omega)
    have cap : M*C≤2^h+M := by
      have hdiv := Nat.mul_div_le (2^h) M
      change M*(2^h / M+1)≤2^h+M
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have gap := Nat.dvd_sub (dvd_mul_left C M) dx
    have := Nat.le_of_dvd (by omega : 0<M*C-2^h) gap
    omega
  by_contra! no
  have only {q : ℕ} (pr : q.Prime) (dv : q∣C) : q=2 := by
    by_contra ne
    exact no h q pr ne ((Nat.le_of_dvd (by omega : 0<C) dv).trans cHigh) dv
  exact notPow _ (Nat.eq_prime_pow_of_unique_prime_dvd (by omega : C≠0) only)

/-- Each interval of 2M² consecutive integer heights contains a prefix
divisible by the same odd prime at most 2M. -/
theorem recurring_small_prime {M : ℕ} (large : 1<M) (oddM : Odd M) :
    ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≤2*M ∧
      ∀ lo : ℕ, ∃ h, lo≤h ∧ h<lo+2*M*M ∧ q∣binaryCeil M h := by
  obtain ⟨r,q,pr,ne,small,hit⟩ := small_odd_divisor large
  refine ⟨q,pr,ne,small,?_⟩
  let L := (M*q).totient
  have pos : 0<L := Nat.totient_pos.mpr (Nat.mul_pos (by omega) pr.pos)
  have cap : L≤2*M*M := (Nat.totient_le _).trans (by nlinarith [Nat.mul_le_mul_left M small])
  have co : Nat.Coprime 2 (M*q) := (oddM.mul (pr.eq_two_or_odd'.resolve_left ne)).coprime_two_left
  have unit : 2^L ≡ 1 [MOD M*q] := Nat.ModEq.pow_totient co
  have cut (h : ℕ) : 2^h ≡ 2^(h%L) [MOD M*q] := by
    nth_rw 1 [←Nat.div_add_mod h L]
    rw [pow_add,pow_mul]
    simpa only [one_pow,one_mul] using ((unit.pow (h/L)).mul_right (2^(h%L)))
  have transfer {h : ℕ} (res : h%L=r%L) : q∣binaryCeil M h := by
    have eq : 2^h ≡ 2^r [MOD M*q] := (cut h).trans (res ▸ (cut r).symm)
    have div : 2^h/M ≡ 2^r/M [MOD q] := by
      change 2^h/M%q=2^r/M%q
      rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self]
      exact congrArg (fun a : ℕ => a/M) eq
    exact ((div.add_right 1).dvd_iff dvd_rfl).mpr hit
  intro lo
  let x := L*(lo/L)+r%L
  have rem : x%L=r%L := by simp [x,Nat.add_mod]
  have dist := Nat.div_add_mod lo L
  have loRem := Nat.mod_lt lo pos
  have rRem := Nat.mod_lt r pos
  by_cases h : lo≤x
  · exact ⟨x,h,by dsimp [x]; omega,transfer rem⟩
  · exact ⟨x+L,by dsimp [x]; omega,by omega,transfer (by simpa using rem)⟩

/-- Every interior integer height between successive path primes is a
dyadic multiple of the lower prime. This general arithmetic version
allows that dyadic multiple to be supplied as C. -/
theorem interpolate {M h k C : ℕ} (hk : 0<k) (hc : 0<C)
    (step : binaryCeil M (h+k)+1 = 2^k*C) : binaryCeil M h=C := by
  let A := 2^(h+k)/M
  have high : A+2=2^k*C := step
  have two : 2≤2^k := by
    change 2^1≤2^k
    exact Nat.pow_le_pow_right (by decide) hk
  have one : C-1+1=C := by omega
  have low : (C-1)*2^k+2^k=2^k*C := by
    calc
      (C-1)*2^k+2^k = (C-1+1)*2^k := by rw [Nat.add_mul,Nat.one_mul]
      _ = _ := by rw [one,Nat.mul_comm]
  have div : A/2^k=C-1 := Nat.div_eq_of_lt_le (by omega) (by rw [one,Nat.mul_comm]; omega)
  have scale : A/2^k=2^h/M := by
    dsimp [A]
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm M, ←Nat.div_div_eq_div_mul,
      pow_add, Nat.mul_div_cancel _ (by omega : 0<2^k)]
  unfold binaryCeil
  omega

/-- A segment all of whose prefixes are primes greater than 2M after
removing powers of two has fewer than 2M² integer heights. -/
theorem span_lt {M lo hi : ℕ} (large : 1<M) (oddM : Odd M)
    (good : ∀ h, lo≤h → h≤hi → ∃ p j : ℕ, p.Prime ∧ 2*M<p ∧ binaryCeil M h=2^j*p) :
    hi<lo+2*M*M := by
  obtain ⟨q,pr,ne,small,recurs⟩ := recurring_small_prime large oddM
  obtain ⟨h,low,high,dv⟩ := recurs lo
  by_contra! bad
  obtain ⟨p,j,pp,big,eq⟩ := good h low (by omega)
  rw [eq] at dv
  rcases pr.dvd_mul.mp dv with two | right
  · exact ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow two))
  · have := (Nat.prime_dvd_prime_iff_eq pr pp).mp right
    omega

end CeilingUnaryBlock

/-!
# A binary exponent along a path of ordinary factors

If the binary numerator dominates the odd carry, descending through one
ordinary shift preserves a representation with bounded carry. The odd
factor h absorbs both the 257-charge and all sibling primes.
-/
namespace LargestChildCarry

theorem descend {p M D N b h q : ℕ}
    (state : M*p=2^N+D) (edge : p+1=2^b*h*q) (bpos : 0<b)
    (carry : 0<D) (bound : D≤M) (large : 2*M<2^N)
    (oddM : Odd M) (oddH : Odd h) (oddQ : Odd q) :
    ∃ d : ℕ, 0<d ∧ Odd d ∧ d≤M*h ∧ 2^b*d=D+M ∧
      b<N ∧ (M*h)*q=2^(N-b)+d := by
  have total : 2^b*(M*h*q)=2^N+(D+M) := by
    calc
      _ = M*(p+1) := by rw [edge]; ring
      _ = _ := by rw [Nat.mul_add,state]; omega
  have high : b<N := by
    by_contra! low
    have dv : 2^N ∣ 2^b*(M*h*q) :=
      dvd_mul_of_dvd_left (pow_dvd_pow 2 low) _
    rw [total] at dv
    have rest : 2^N∣D+M := (Nat.dvd_add_right (dvd_refl _)).mp dv
    have := Nat.le_of_dvd (by omega : 0<D+M) rest
    omega
  have eq : 2^N=2^b*2^(N-b) := by rw [←pow_add]; congr 1; omega
  have dv : 2^b∣D+M := by
    have left : 2^b∣2^N := pow_dvd_pow 2 high.le
    exact (Nat.dvd_add_right left).mp (total ▸ dvd_mul_right _ _)
  obtain ⟨d,dd⟩ := dv
  have part : M*h*q=2^(N-b)+d := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0<(2:ℕ)) b)
    rw [total,eq,dd,Nat.mul_add]
  have oddSum := (oddM.mul oddH).mul oddQ
  rw [part] at oddSum
  have ev : Even (2^(N-b)) := even_two.pow_of_ne_zero (by omega)
  have od : Odd d := (Nat.odd_add'.mp oddSum).mpr ev
  have tw : 2≤(2:ℕ)^b := by simpa using Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤b by omega)
  have mid := Nat.mul_le_mul_right d tw
  have posH := oddH.pos
  have hm : M≤M*h := Nat.le_mul_of_pos_right M posH
  exact ⟨d,od.pos,od,by omega,dd.symm,high,part⟩

end LargestChildCarry

/-! Dyadic ceilings between consecutive ordinary primes on an unmarked path. -/
namespace LargestChildIntermediate

theorem ceil_of_carry {M x D q : ℕ} (hm : 0<M) (hd : 0<D) (small : D≤M)
    (eq : M*q=x+D) : x/M+1=q := by
  cases q with
  | zero => simp at eq; omega
  | succ q =>
    have h1 : q≤x/M := (Nat.le_div_iff_mul_le hm).mpr (by nlinarith)
    have h2 : x/M<q+1 := (Nat.div_lt_iff_lt_mul hm).mpr (by nlinarith)
    omega

/-- The interior heights of an edge are powers of two times its lower prime.
The numerator shifts down b binary places and the denominator stays fixed. -/
theorem interior {M n b d q : ℕ} (hm : 0<M) (hd : 0<d)
    (child : M*q=2^n+d) (edgeBound : 2^b*d≤2*M)
    {j : ℕ} (inside : j<b) : 2^(n+j)/M+1=2^j*q := by
  have divPower := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show j+1≤b by omega)
  rw [pow_succ] at divPower
  have bound := Nat.mul_le_mul_right d divPower
  apply ceil_of_carry (D:=2^j*d) hm (by positivity)
  · nlinarith
  · rw [pow_add]
    calc
      M*(2^j*q) = 2^j*(M*q) := by ring
      _ = _ := by rw [child]; ring

/-- A run consists of adjacent high vertices. An edge presents the data
derived from the product balance by the carry descent theorem. -/
inductive Run (M : ℕ) : ℕ → ℕ → Prop
  | vertex {n p D : ℕ} (prime : p.Prime) (large : 2*M<p)
      (positive : 0<D) (small : D≤M) (state : M*p=2^n+D) : Run M n n
  | step {lo n b p q D d : ℕ} (prev : Run M lo n)
      (top : p.Prime) (topLarge : 2*M<p) (pos : 0<D) (small : D≤M)
      (state : M*p=2^(n+b)+D) (bottom : q.Prime) (bottomLarge : 2*M<q)
      (child : M*q=2^n+d) (childPos : 0<d) (edge : 2^b*d=D+M) :
      Run M lo (n+b)

end LargestChildIntermediate

namespace LargestChildPathBound

inductive Path : ℕ → ℕ → Prop
  | terminal : Path 1 1
  | step {p b A q cost : ℕ} (prime : p.Prime) (oddP : Odd p)
      (positive : 0<b) (oddA : Odd A) (edge : p+1=2^b*A*q)
      (tail : Path q cost) : Path p (A*cost)

theorem facts {p cost : ℕ} (path : Path p cost) :
    Odd p ∧ 0<cost ∧ (p=1 ∨ p.Prime) := by
  induction path with
  | terminal => exact ⟨by decide, by decide, Or.inl rfl⟩
  | step prime oddP positive oddA edge tail ih =>
    exact ⟨oddP,Nat.mul_pos oddA.pos ih.2.1,Or.inr prime⟩

theorem twice_le_pow (n : ℕ) : 2*n≤2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      rw [pow_succ]
      omega

theorem big_prime {M p N D H : ℕ} (large : 5≤M) (cap : M≤H) (high : 2*H<N)
    (state : M*p=2^N+D) : 2*M<p ∧ 2*M<2^N := by
  have sq := Nat.mul_self_le_mul_self (twice_le_pow H)
  have powle := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show H+H≤N by omega)
  rw [pow_add] at powle
  have sqcap := Nat.mul_self_le_mul_self cap
  constructor
  · by_contra! hp
    have := Nat.mul_le_mul_left M hp
    nlinarith
  · nlinarith

def Good (M lo hi : ℕ) := ∀ h, lo≤h → h≤hi →
    ∃ p j : ℕ, p.Prime ∧ 2*M<p ∧ CeilingUnaryBlock.binaryCeil M h=2^j*p

theorem follow {p cost : ℕ} (path : Path p cost) {M N D H I T : ℕ}
    (large : 5≤M) (oddM : Odd M) (cap : M*cost≤H)
    (state : M*p=2^N+D) (pos : 0<D) (small : D≤M) (high : 2*H<N)
    (bottom : N≤T) (top : T≤I) (room : 18*(I-T)≤5*M*M)
    (good : Good M N T) : I≤3*H*H := by
  induction path generalizing M N D T with
  | terminal =>
    simp only [Nat.mul_one] at cap state
    have := twice_le_pow N
    omega
  | @step p b A q cost prime oddP positive oddA edge tail ih =>
    have f := facts tail
    have cap' : (M*A)*cost≤H := by simpa [Nat.mul_assoc] using cap
    have limit : M*A≤H := (Nat.le_mul_of_pos_right _ f.2.1).trans cap'
    have grows : M≤M*A := Nat.le_mul_of_pos_right _ oddA.pos
    have bounded := grows.trans limit
    obtain ⟨_,big⟩ := big_prime large bounded high state
    obtain ⟨d,dp,_,ds,rel,bN,child⟩ :=
      LargestChildCarry.descend state edge positive pos small big oddM oddA f.1
    have bnd : b≤M := by
      have pwr := Nat.le_mul_of_pos_right (2^b) dp
      have lin := twice_le_pow b
      omega
    have span := CeilingUnaryBlock.span_lt (by omega : 1<M) oddM good
    have linear := Nat.mul_le_mul_right M large
    have spent : 2*(I-(N-b))≤5*M*M := by
      have split : I-(N-b)=(I-T)+(T-N)+b := by omega
      rw [split]
      nlinarith [show T-N<2*M*M by omega]
    by_cases low : N-b≤2*H
    · have split : I=(I-(N-b))+(N-b) := by omega
      have sq := Nat.mul_self_le_mul_self bounded
      have lin := Nat.mul_le_mul_right H (large.trans bounded)
      nlinarith
    have high' : 2*H<N-b := by omega
    have large' := large.trans grows
    have qb := (big_prime large' limit high' child).1
    have primeQ : q.Prime := f.2.2.resolve_left (by omega)
    have atChild : CeilingUnaryBlock.binaryCeil (M*A) (N-b)=q :=
      LargestChildIntermediate.ceil_of_carry (by omega) dp ds child
    by_cases one : A=1
    · subst A
      simp only [Nat.mul_one] at child ds qb atChild
      apply ih large oddM (by simpa using cap') child dp ds high' (by omega : N-b≤T) top room
      intro h lo hi
      by_cases upper : N≤h
      · exact good h upper hi
      have between : h-(N-b)<b := by omega
      have v := LargestChildIntermediate.interior (by omega : 0<M) dp child
        (show 2^b*d≤2*M by omega) between
      exact ⟨q,h-(N-b),primeQ,qb,by simpa [CeilingUnaryBlock.binaryCeil, show (N-b)+(h-(N-b))=h by omega] using v⟩
    · have trip : 3≤A := by obtain ⟨k,hk⟩ := oddA; omega
      have jump := Nat.mul_le_mul_left M trip
      have sq := Nat.mul_self_le_mul_self jump
      apply ih large' (oddM.mul oddA) cap' child dp ds high' (le_refl _) (by omega) (by nlinarith)
      intro h lo hi
      obtain rfl := le_antisymm hi lo
      exact ⟨q,0,primeQ,qb,by simpa using atChild⟩

theorem root_bound {p cost M N H : ℕ} (path : Path p cost) (prime : p.Prime)
    (large : 5≤M) (oddM : Odd M) (cap : M*cost≤H) (initial : M*p=2^N+1) :
    N≤3*H*H := by
  have limit := (Nat.le_mul_of_pos_right M (facts path).2.1).trans cap
  by_cases low : N≤2*H
  · nlinarith [Nat.mul_le_mul_right H (large.trans limit)]
  have big := (big_prime large limit (by omega) initial).1
  apply follow path large oddM cap initial (by decide) (by omega) (by omega)
    (le_refl N) (le_refl N) (by simp)
  intro h lo hi
  obtain rfl := le_antisymm hi lo
  exact ⟨p,0,prime,big,by simpa [CeilingUnaryBlock.binaryCeil] using
    LargestChildIntermediate.ceil_of_carry (by omega : 0<M) (by decide : 0<1) (by omega : 1≤M) initial⟩

#print axioms root_bound
end LargestChildPathBound


/-! Canonical largest-child paths in a subfactor of the binary seed.
The supply and valuation identities come from Fixed257ActualDivisorCount
and its public Erdős 1052 unitary-product ancestors. -/
namespace LargestChildForest
open Finset

def factors (P : Finset ℕ) (X : ℕ) := P.filter (fun r => r ∣ X)
def children (P : Finset ℕ) (p : ℕ) := factors P (p+1)
noncomputable def pick (S : Finset ℕ) := if h : S.Nonempty then S.max' h else 1
noncomputable def sides (S : Finset ℕ) := S.erase (pick S)

theorem pick_mem {S : Finset ℕ} (h : S.Nonempty) : pick S ∈ S := by
  simp only [pick,dif_pos h]
  exact S.max'_mem h

theorem le_pick {S : Finset ℕ} {p : ℕ} (hp : p∈S) : p≤pick S := by
  have h : S.Nonempty := ⟨p,hp⟩
  simp only [pick,dif_pos h]
  exact S.le_max' p hp

theorem split (S : Finset ℕ) : (∏ r∈S,r)= (∏r∈sides S,r)*pick S := by
  by_cases h : S.Nonempty
  · simpa [sides,Nat.mul_comm] using (Finset.mul_prod_erase S id (pick_mem h)).symm
  · have eq := Finset.not_nonempty_iff_eq_empty.mp h
    simp [eq,sides,pick]

inductive Trace (P : Finset ℕ) : ℕ → List ℕ → Prop
  | leaf {p} (mem : p∈P) (stop : children P p=∅) : Trace P p [p]
  | step {p ps} (mem : p∈P) (nonempty : (children P p).Nonempty)
      (next : Trace P (pick (children P p)) ps) : Trace P p (p::ps)

structure Forest (P : Finset ℕ) (F e : ℕ) : Prop where
  ordinary : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257
  root_product : F=∏r∈factors P F,r
  shift_product : ∀ p∈P, p+1=2^(p+1).factorization 2 * 257^(p+1).factorization 257 *
    ∏r∈children P p,r
  owner : ∀ r∈P, ∀ p∈P, ∀ q∈P, r∣p+1 → r∣q+1 → p=q
  root_free : ∀ r∈factors P F, ∀ p∈P, ¬r∣p+1
  charge : 1+∑p∈P,(p+1).factorization 257=e

-- Prime-power grouping adapted from Fixed257CanonicalFibre.grouped.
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

theorem forest_of_balance {a e F : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (he : 0<e) (seed : (2^a+1).factorization 257=1)
    (divF : F∣2^a+1) (f2 : ¬2∣F) (f257 : ¬257∣F) : Forest P F e := by
  have hz : Nat.Prime 257 := by norm_num
  have core (r : ℕ) (rp : r.Prime) (rd : r∣257^e) : r∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp hz).mp (rp.dvd_of_dvd_pow rd))
  have excl {r : ℕ} (h : r≠257) : r∉({257}:Finset ℕ) := by simpa using h
  obtain ⟨sh,rt,unique,free,rsq,csq,_,_⟩ := OriginalSupply.facts
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) core bal
  refine ⟨hP,?_,?_,?_,?_,Fixed257CanonicalFibre.all_charge hP bal he seed⟩
  · have nz : F≠0 := fun eq => f2 (by simp [eq])
    have packed := grouped (T:=factors P F) nz (fun r hr => hP r (mem_filter.mp hr).1)
      (fun r pr ne2 ne257 => ⟨fun rd => mem_filter.mpr ⟨rt r pr ne2 (excl ne257) (rd.trans divF),rd⟩,
        fun mem => (mem_filter.mp mem).2⟩) (by
          intro r hr sq
          obtain ⟨pr,ne2,ne257⟩ := hP r (mem_filter.mp hr).1
          exact rsq r pr ne2 (excl ne257) ((by simpa [pow_two] using sq : r*r∣F).trans divF))
    simpa [Nat.factorization_eq_zero_of_not_dvd f2,Nat.factorization_eq_zero_of_not_dvd f257] using packed
  · intro p hp
    apply grouped (Nat.succ_ne_zero p) (fun r hr => hP r (mem_filter.mp hr).1)
    · intro r pr ne2 ne257
      exact ⟨fun rd => mem_filter.mpr ⟨sh r pr ne2 (excl ne257) p hp rd,rd⟩,
        fun mem => (mem_filter.mp mem).2⟩
    · intro r hr sq
      obtain ⟨pr,ne2,ne257⟩ := hP r (mem_filter.mp hr).1
      exact csq r pr ne2 (excl ne257) p hp (by simpa [pow_two] using sq)
  · intro r hr
    obtain ⟨pr,ne2,ne257⟩ := hP r hr
    exact unique r pr ne2 (excl ne257)
  · intro r hr
    obtain ⟨hm,rd⟩ := mem_filter.mp hr
    obtain ⟨pr,ne2,ne257⟩ := hP r hm
    exact free r pr ne2 (excl ne257) (rd.trans divF)

variable {P : Finset ℕ} {F e : ℕ}

theorem smaller (G : Forest P F e) {p r : ℕ} (hp : p∈P) (hr : r∈children P p) : r<p := by
  obtain ⟨rm,div⟩ := mem_filter.mp hr
  have rp := G.ordinary r rm
  have pp := G.ordinary p hp
  have ro := rp.1.eq_two_or_odd.resolve_left rp.2.1
  have po := pp.1.eq_two_or_odd.resolve_left pp.2.1
  have le := Nat.le_of_dvd (by omega : 0<p+1) div
  have ne : r≠p := by
    rintro rfl
    exact rp.1.not_dvd_one ((Nat.dvd_add_right (dvd_refl r)).mp div)
  omega

theorem exists_trace (G : Forest P F e) (p : ℕ) (hp : p∈P) : ∃ ps, Trace P p ps := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases nonempty : (children P p).Nonempty
    · have mem := pick_mem nonempty
      obtain ⟨xs,tail⟩ := ih _ (smaller G hp mem) (mem_filter.mp mem).1
      exact ⟨p::xs,.step hp nonempty tail⟩
    · exact ⟨[p],.leaf hp (Finset.not_nonempty_iff_eq_empty.mp nonempty)⟩

theorem trace_properties (G : Forest P F e) {p : ℕ} {xs : List ℕ} (t : Trace P p xs) :
    (∀q∈xs,q∈P ∧ q≤p) ∧ xs.Pairwise (·>·) := by
  induction t with
  | leaf mem stop => simpa using mem
  | @step p ps mem ne tail ih =>
    have small := smaller G mem (pick_mem ne)
    refine ⟨?_,List.pairwise_cons.mpr ⟨?_,ih.2⟩⟩
    · intro q h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨mem,le_rfl⟩
      · exact ⟨(ih.1 q h).1,(ih.1 q h).2.trans small.le⟩
    · intro q h
      exact (ih.1 q h).2.trans_lt small

/-- Every visited prime is in the canonical ordinary descendant set. -/
theorem trace_descendants {p : ℕ} {xs : List ℕ} (t : Trace P p xs)
    (root : p∈Fixed257CanonicalFibre.descendants P F) :
    xs.toFinset ⊆ Fixed257CanonicalFibre.descendants P F := by
  classical
  induction t with
  | leaf mem stop => simpa using root
  | @step p ps mem nonempty tail ih =>
    have hq := mem_filter.mp (pick_mem nonempty)
    obtain ⟨_,r,hr,div,path⟩ := mem_filter.mp root
    have next : pick (children P p)∈Fixed257CanonicalFibre.descendants P F :=
      mem_filter.mpr ⟨hq.1,r,hr,div,path.tail ⟨mem,hq.1,hq.2⟩⟩
    simpa [Finset.insert_subset_iff] using And.intro root (ih next)

noncomputable def sidePool (P : Finset ℕ) (F : ℕ) (V : Finset ℕ) :=
  sides (factors P F) ∪ V.biUnion (fun p => sides (children P p))

theorem side_product (G : Forest P F e) {V : Finset ℕ} (sub : V⊆P) :
    (∏r∈sides (factors P F),r) * (∏p∈V, ∏r∈sides (children P p),r)
       = ∏r∈sidePool P F V,r := by
  have dis : Set.PairwiseDisjoint (↑V) (fun p => sides (children P p)) := by
    intro p hp q hq ne
    apply Finset.disjoint_left.mpr
    intro r hr hs
    have r1 := mem_filter.mp (Finset.mem_of_mem_erase hr)
    have r2 := mem_filter.mp (Finset.mem_of_mem_erase hs)
    exact ne (G.owner r r1.1 p (sub hp) q (sub hq) r1.2 r2.2)
  have roots : Disjoint (sides (factors P F)) (V.biUnion (fun p => sides (children P p))) := by
    apply Finset.disjoint_left.mpr
    intro r hr hs
    obtain ⟨p,hp,hm⟩ := Finset.mem_biUnion.mp hs
    exact G.root_free r (Finset.mem_of_mem_erase hr) p (sub hp) (mem_filter.mp (Finset.mem_of_mem_erase hm)).2
  rw [sidePool,Finset.prod_union roots,Finset.prod_biUnion dis]

theorem charge_cap (G : Forest P F e) {V : Finset ℕ} (sub : V⊆P) :
    1+∑p∈V,(p+1).factorization 257≤e := by
  rw [←G.charge]
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg sub (by simp)) _

/-- The combined initial and edge multipliers are bounded even on any
subset of the actual path, hence on every high prefix of the run. -/
theorem multiplier_cap (G : Forest P F e) {V : Finset ℕ} (sub : V⊆P) (K : ℕ)
    (small : ∀r∈sidePool P F V,r≤K) :
    (257*(∏r∈sides (factors P F),r)) *
      (∏p∈V, (257^(p+1).factorization 257)*(∏r∈sides (children P p),r))
    ≤ 257^e * primorial K := by
  let S := sidePool P F V
  have all (r : ℕ) (hr : r∈S) : r∈P := by
    rcases Finset.mem_union.mp hr with hm|hm
    · exact (mem_filter.mp (Finset.mem_of_mem_erase hm)).1
    · obtain ⟨p,_,h⟩ := Finset.mem_biUnion.mp hm
      exact (mem_filter.mp (Finset.mem_of_mem_erase h)).1
  have primeSub : S⊆(Finset.range (K+1)).filter Nat.Prime := by
    intro r hr
    exact mem_filter.mpr ⟨mem_range.mpr (by have := small r hr; omega),(G.ordinary r (all r hr)).1⟩
  have cap : (∏r∈S,r)≤primorial K := by
    apply Nat.le_of_dvd (by
      unfold primorial
      exact prod_pos (fun p hp => (mem_filter.mp hp).2.pos))
    exact Finset.prod_dvd_prod_of_subset _ _ id primeSub
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  have eq : (257*(∏r∈sides (factors P F),r)) *
      (257^(∑p∈V,(p+1).factorization 257) * (∏p∈V,∏r∈sides (children P p),r)) =
      257^(1+∑p∈V,(p+1).factorization 257) * ∏r∈S,r := by
    rw [pow_add,pow_one,←side_product G sub]
    ac_rfl
  rw [eq]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (charge_cap G sub)) cap

/-- The exact contribution at every visited vertex, including leaves
(where pick=1), together with its positive dyadic exponent. -/
theorem edge (G : Forest P F e) {p : ℕ} (hp : p∈P) :
    p+1=2^(p+1).factorization 2 *
      (257^(p+1).factorization 257*(∏r∈sides (children P p),r))*pick (children P p) ∧
    0<(p+1).factorization 2 := by
  constructor
  · calc
      _ = _ := G.shift_product p hp
      _ = (2^(p+1).factorization 2 * 257^(p+1).factorization 257) *
          ((∏r∈sides (children P p),r)*pick (children P p)) :=
        congrArg (fun x : ℕ => (2^(p+1).factorization 2 * 257^(p+1).factorization 257)*x) (split _)
      _ = _ := by simp only [Nat.mul_assoc]
  · have odd := (G.ordinary p hp).1.eq_two_or_odd.resolve_left (G.ordinary p hp).2.1
    exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) (by omega)

theorem actual_spine (G : Forest P F e) (big : 1<F) :
    ∃ ps, Trace P (pick (factors P F)) ps ∧ ps.Pairwise (·>·) ∧
      ps.toFinset ⊆ Fixed257CanonicalFibre.descendants P F ∧
      F=(∏r∈sides (factors P F),r)*pick (factors P F) := by
  classical
  have ne : (factors P F).Nonempty := by
    by_contra empty
    have ff := G.root_product
    rw [Finset.not_nonempty_iff_eq_empty.mp empty] at ff
    simp at ff
    omega
  have hm := pick_mem ne
  have mem := mem_filter.mp hm
  obtain ⟨ps,t⟩ := exists_trace G _ mem.1
  have root : pick (factors P F)∈Fixed257CanonicalFibre.descendants P F :=
    mem_filter.mpr ⟨mem.1,_,mem.1,mem.2,Relation.ReflTransGen.refl⟩
  exact ⟨ps,t,(trace_properties G t).2,trace_descendants t root,G.root_product.trans (split _)⟩

#print axioms forest_of_balance
#print axioms actual_spine
#print axioms edge
#print axioms side_product
#print axioms multiplier_cap
end LargestChildForest


namespace LargestChildForest
open Finset

def primeFibre (l : ℕ) := (256^l+1)/257

theorem prime_index_forest {m e l : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (he : 0<e) (seed : (2^(8*m)+1).factorization 257=1)
    (om : Odd m) (hl : l.Prime) (dl : l∣m) :
    Forest P (primeFibre l) e ∧ 1<primeFibre l ∧ 257*primeFibre l=2^(8*l)+1 := by
  obtain ⟨k,rfl⟩ := dl
  obtain ⟨ol,ok⟩ := Nat.odd_mul.mp om
  have binary (n : ℕ) : (2:ℕ)^(8*n)=256^n := by rw [pow_mul]; rfl
  have dv : 257∣256^l+1 := by simpa using ol.nat_add_dvd_pow_add_pow 256 1
  have eq : primeFibre l*257=256^l+1 := Nat.div_mul_cancel dv
  have lift : 256^l+1∣2^(8*(l*k))+1 := by
    rw [binary,pow_mul]
    simpa using ok.nat_add_dvd_pow_add_pow ((256:ℕ)^l) 1
  have fdiv : primeFibre l∣2^(8*(l*k))+1 :=
    (show primeFibre l∣256^l+1 from ⟨257,eq.symm⟩).trans lift
  have f2 : ¬2∣primeFibre l := by
    intro d
    have bad := d.trans fdiv
    have pos : 0<8*(l*k) := by have := om.pos; omega
    have even := pow_dvd_pow 2 pos
    simp only [pow_one] at even
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right even).mp bad)
  have f257 : ¬257∣primeFibre l := by
    intro d
    have sq : 257^2∣2^(8*(l*k))+1 := by
      apply Dvd.dvd.trans _ lift
      rw [←eq,pow_two]
      exact Nat.mul_dvd_mul d dvd_rfl
    have pr : Nat.Prime 257 := by norm_num
    have h := (pr.pow_dvd_iff_le_factorization (by positivity)).mp sq
    omega
  have lb := Nat.pow_le_pow_right (by decide : 0<256) hl.two_le
  norm_num at lb
  exact ⟨forest_of_balance hP bal he seed fdiv f2 f257,by omega,by rw [binary,Nat.mul_comm]; exact eq⟩

noncomputable def multiplier (P : Finset ℕ) (p : ℕ) :=
  257^(p+1).factorization 257 * (∏r∈sides (children P p),r)

theorem odd_product {P : Finset ℕ} {e F : ℕ} (G : Forest P F e) {S : Finset ℕ}
    (sub : S⊆P) : Odd (∏r∈S,r) := by
  apply Finset.prod_induction id Odd (fun _ _ => Odd.mul) (by decide)
  intro r hr
  exact (G.ordinary r (sub hr)).1.eq_two_or_odd'.resolve_left (G.ordinary r (sub hr)).2.1

theorem multiplier_odd {P : Finset ℕ} {e F : ℕ} (G : Forest P F e) (p : ℕ) :
    Odd (multiplier P p) := by
  exact ((by decide : Odd 257).pow).mul (odd_product G
    (fun _ hr => (mem_filter.mp (Finset.mem_of_mem_erase hr)).1))

#print axioms prime_index_forest
end LargestChildForest


namespace LargestChildForest
open Finset

/-- The terminal shift is included in the charge and in the height path. -/
theorem path_of_trace {P : Finset ℕ} {F e p : ℕ} {xs : List ℕ} (G : Forest P F e)
    (t : Trace P p xs) :
    LargestChildPathBound.Path p (∏v∈xs.toFinset,multiplier P v) := by
  classical
  induction t with
  | @leaf p hp stop =>
    have ep := edge G hp
    have endp : pick (children P p)=1 := by simp [stop,pick]
    rw [endp] at ep
    have st := G.ordinary p hp
    have h := LargestChildPathBound.Path.step st.1 (st.1.eq_two_or_odd'.resolve_left st.2.1)
      ep.2 (multiplier_odd G p) ep.1 LargestChildPathBound.Path.terminal
    simpa using h
  | @step p ps hp nonempty tail ih =>
    have ep := edge G hp
    have st := G.ordinary p hp
    have ne : p∉ps.toFinset := by
      intro mem
      have below := ((trace_properties G tail).1 p (List.mem_toFinset.mp mem)).2
      have lt := smaller G hp (pick_mem nonempty)
      omega
    rw [List.toFinset_cons,Finset.prod_insert ne]
    exact LargestChildPathBound.Path.step st.1 (st.1.eq_two_or_odd'.resolve_left st.2.1)
      ep.2 (multiplier_odd G p) ep.1 ih

/-- The ordinary prime forest of the actual prime-index quotient has a greedy
path. Bounding all the other immediate children on that path and at its
artificial top bounds the index, uniformly over the rest of the forest. -/
theorem prime_index_spine_bound {m e l : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (he : 0<e) (seed : (2^(8*m)+1).factorization 257=1)
    (om : Odd m) (hl : l.Prime) (dl : l∣m) :
    ∃ xs, Trace P (pick (factors P (primeFibre l))) xs ∧ xs.Pairwise (·>·) ∧
      xs.toFinset ⊆ Fixed257CanonicalFibre.descendants P (primeFibre l) ∧
      ∀ K, (∀r∈sidePool P (primeFibre l) xs.toFinset,r≤K) →
        8*l≤3*(257^e*primorial K)*(257^e*primorial K) := by
  classical
  obtain ⟨G,big,init⟩ := prime_index_forest hP bal he seed om hl dl
  obtain ⟨xs,t,desc,subset,root⟩ := actual_spine G big
  refine ⟨xs,t,desc,subset,?_⟩
  intro K small
  let R := sides (factors P (primeFibre l))
  let M := 257*(∏r∈R,r)
  have g : ∀r∈R,r∈P := fun _ hr => (mem_filter.mp (Finset.mem_of_mem_erase hr)).1
  have oddR := odd_product G g
  have hm : Odd M := (by decide : Odd 257).mul oddR
  have lb : 5≤M := by
    have h := Nat.mul_le_mul_left 257 oddR.pos
    dsimp [M]
    omega
  have nonempty : (factors P (primeFibre l)).Nonempty := by
    by_contra no
    have f := G.root_product
    rw [Finset.not_nonempty_iff_eq_empty.mp no,Finset.prod_empty] at f
    omega
  have prime := (hP _ (mem_filter.mp (pick_mem nonempty)).1).1
  apply LargestChildPathBound.root_bound (path_of_trace G t) prime lb hm
    (multiplier_cap G (fun v hv => ((trace_properties G t).1 v (List.mem_toFinset.mp hv)).1) K small)
  change (257*(∏r∈sides (factors P (primeFibre l)),r))*(pick (factors P (primeFibre l)))=_
  rw [Nat.mul_assoc,←root,init]

#print axioms path_of_trace
#print axioms prime_index_spine_bound
end LargestChildForest

set_option maxRecDepth 8192

namespace Fixed257LinearArithmetic
open LargestChildPathBound

/-- Every eligible divisor of the full path multiplier has a recurring
ceiling divisible by 257, with return time at most sixteen times the divisor. -/
def Hits (L : ℕ) := ∀ M, M∣L → 257∣M → ∀ lo, ∃ h, lo≤h ∧ h<lo+16*M ∧
    257∣CeilingUnaryBlock.binaryCeil M h

theorem follow {p cost : ℕ} (path : LargestChildPathBound.Path p cost) {M N D H I T : ℕ}
    (large : 5≤M) (oddM : Odd M) (cap : M*cost≤H)
    (state : M*p=2^N+D) (pos : 0<D) (small : D≤M) (high : 2*H<N)
    (bottom : N≤T) (top : T≤I) (room : I-T≤9*M)
    (seven : 257∣M) (hits : Hits (M*cost)) (good : Good M N T) : I≤28*H := by
  induction path generalizing M N D T with
  | terminal =>
    simp only [Nat.mul_one] at cap state
    have := twice_le_pow N
    omega
  | @step p b A q cost prime oddP positive oddA edge tail ih =>
    have f := facts tail
    have cap' : (M*A)*cost≤H := by simpa [Nat.mul_assoc] using cap
    have limit : M*A≤H := (Nat.le_mul_of_pos_right _ f.2.1).trans cap'
    have grows : M≤M*A := Nat.le_mul_of_pos_right _ oddA.pos
    have bounded := grows.trans limit
    obtain ⟨_,big⟩ := big_prime large bounded high state
    obtain ⟨d,dp,_,ds,rel,bN,child⟩ :=
      LargestChildCarry.descend state edge positive pos small big oddM oddA f.1
    have bnd : b≤M := by
      have pwr := Nat.le_mul_of_pos_right (2^b) dp
      have lin := twice_le_pow b
      omega
    have mpos : 0<M := by omega
    have m257 := Nat.le_of_dvd mpos seven
    obtain ⟨x,xlo,xd,xdv⟩ := hits M (by exact dvd_mul_right M _) seven N
    have span : T<N+16*M := by
      by_contra! no
      obtain ⟨v,j,pv,vbig,xeq⟩ := good x xlo (by omega)
      rw [xeq] at xdv
      rcases (show Nat.Prime 257 by norm_num).dvd_mul.mp xdv with two | vp
      · have impossible := (show Nat.Prime 257 by norm_num).dvd_of_dvd_pow two
        norm_num at impossible
      · have same := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) pv).mp vp
        omega
    have spent : I-(N-b)≤26*M := by omega
    by_cases low : N-b≤2*H
    · omega
    have high' : 2*H<N-b := by omega
    have large' := large.trans grows
    have qb := (big_prime large' limit high' child).1
    have primeQ : q.Prime := f.2.2.resolve_left (by omega)
    have atChild : CeilingUnaryBlock.binaryCeil (M*A) (N-b)=q :=
      LargestChildIntermediate.ceil_of_carry (by omega) dp ds child
    by_cases one : A=1
    · subst A
      simp only [Nat.mul_one] at child ds qb atChild
      apply ih large oddM (by simpa using cap') child dp ds high' (by omega : N-b≤T) top room seven (by simpa using hits)
      intro h lo hi
      by_cases upper : N≤h
      · exact good h upper hi
      have between : h-(N-b)<b := by omega
      have v := LargestChildIntermediate.interior (by omega : 0<M) dp child
        (show 2^b*d≤2*M by omega) between
      exact ⟨q,h-(N-b),primeQ,qb,by simpa [CeilingUnaryBlock.binaryCeil, show (N-b)+(h-(N-b))=h by omega] using v⟩
    · have trip : 3≤A := by obtain ⟨k,hk⟩ := oddA; omega
      have jump := Nat.mul_le_mul_left M trip
      apply ih large' (oddM.mul oddA) cap' child dp ds high' (le_refl _) (by omega) (by nlinarith) (dvd_mul_of_dvd_left seven _) (by simpa [Nat.mul_assoc] using hits)
      intro h lo hi
      obtain rfl := le_antisymm hi lo
      exact ⟨q,0,primeQ,qb,by simpa using atChild⟩

theorem root_bound {p cost M N H : ℕ} (path : LargestChildPathBound.Path p cost) (prime : p.Prime)
    (large : 5≤M) (oddM : Odd M) (cap : M*cost≤H) (initial : M*p=2^N+1) (seven : 257∣M) (hits : Hits (M*cost)) :
    N≤28*H := by
  have limit := (Nat.le_mul_of_pos_right M (facts path).2.1).trans cap
  by_cases low : N≤2*H
  · omega
  have big := (big_prime large limit (by omega) initial).1
  apply follow path large oddM cap initial (by decide) (by omega) (by omega)
    (le_refl N) (le_refl N) (by simp) seven hits
  intro h lo hi
  obtain rfl := le_antisymm hi lo
  exact ⟨p,0,prime,big,by simpa [CeilingUnaryBlock.binaryCeil] using
    LargestChildIntermediate.ceil_of_carry (by omega : 0<M) (by decide : 0<1) (by omega : 1≤M) initial⟩

end Fixed257LinearArithmetic
set_option maxRecDepth 8192
namespace Ceiling257Lift

theorem expansion {M A s : ℕ} (power : 2^s=1+M*A) (dv : 257∣M) (k : ℕ) :
    ∃ w : ℕ, 2^(k*s)=1+M*(k*A+257*w) := by
  obtain ⟨u,hu⟩ := dv
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w+u*(k*A+257*w)*A,?_⟩
    rw [Nat.succ_mul,pow_add,hw,power,hu]
    ring

/-- If the lifted period has exact 257-valuation, a multiple of 257
occurs among the ceilings in every block of length 257*s. -/
theorem recurring {M A s : ℕ} (large : 1<M) (sp : 0<s)
    (power : 2^s=1+M*A) (dv : 257∣M) (unit : ¬257∣A) (lo : ℕ) :
    ∃ h : ℕ, lo≤h ∧ h<lo+257*s ∧ 257∣2^h/M+1 := by
  have hz : Nat.Prime 257 := by norm_num
  have co := (Nat.Prime.coprime_iff_not_dvd hz).mpr unit
  have ferm := Nat.ModEq.pow_totient co.symm
  have tot : Nat.totient 257=256 := Nat.totient_prime hz
  rw [tot] at ferm
  let r := (256*A^255)%257
  have rr : r*A ≡ 256 [MOD 257] := by
    have reduce : r ≡ 256*A^255 [MOD 257] := Nat.mod_modEq _ _
    apply (reduce.mul_right A).trans
    rw [Nat.mul_assoc,←pow_succ]
    simpa using ferm.mul_left 256
  let L := 257*s
  have lp : 0<L := Nat.mul_pos (by decide) sp
  let k := 257*(lo/L)+r
  let h := k*s
  have base : h=L*(lo/L)+r*s := by dsimp [h,k,L]; ring
  have phase : r*s<L := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) sp
  have dist := Nat.div_add_mod lo L
  have rem := Nat.mod_lt lo lp
  have hit (j : ℕ) (eq : j ≡ r [MOD 257]) : 257∣2^(j*s)/M+1 := by
    obtain ⟨w,hw⟩ := expansion power dv j
    have one : 1/M=0 := Nat.div_eq_of_lt large
    rw [hw,Nat.add_mul_div_left _ _ (by omega : 0<M),one,zero_add]
    have z := (((eq.mul_right A).trans rr).add_right 1)
    have clean : (j*A+257*w+1) ≡ 0 [MOD 257] := by
      change (j*A+257*w+1)%257=0
      simpa [Nat.add_mod,Nat.mul_mod] using (show (j*A+1)%257=0 from z)
    exact (Nat.modEq_zero_iff_dvd).mp clean
  have kr : k ≡ r [MOD 257] := by simp [k,Nat.ModEq,Nat.add_mod]
  by_cases after : lo≤h
  · exact ⟨h,after,by change h<lo+L; omega,hit k kr⟩
  · refine ⟨(k+257)*s,?_,?_,hit _ (by simpa [Nat.ModEq,Nat.add_mod] using kr)⟩
    all_goals rw [Nat.add_mul]; change _; dsimp only [L,h] at *; omega

end Ceiling257Lift
namespace Fixed257PeriodWitness

/-- An odd denominator 257^(t+1) B supplies a linear period if neither
B nor its totient is divisible by 257. -/
theorem witness (t B : ℕ) (oddB : Odd B) (free : ¬257∣B)
    (freeTot : ¬257∣B.totient) :
    ∃ s A : ℕ, 0<s ∧ 257*s≤16*(257^(t+1)*B) ∧
      2^s=1+(257^(t+1)*B)*A ∧ ¬257∣A := by
  have hz : Nat.Prime 257 := by norm_num
  letI : Fact (Nat.Prime 257) := ⟨hz⟩
  let u := 257^t*B.totient
  let s := 16*u
  have bp := oddB.pos
  have tp := Nat.totient_pos.mpr bp
  have up : 0<u := Nat.mul_pos (by positivity) tp
  have sp : 0<s := Nat.mul_pos (by decide) up
  have ub : padicValNat 257 u=t := by
    dsimp [u]
    rw [padicValNat.mul (by positivity) tp.ne',padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd freeTot,Nat.add_zero]
  have lte := padicValNat.pow_sub_pow (p:=257) (x:=2^16) (y:=1)
    (by decide : Odd 257) (by decide) (by decide) (by decide) up.ne'
  have first : padicValNat 257 65535=1 := by
    rw [show 65535=257^1*255 by decide,padicValNat.mul (by decide) (by decide),
      padicValNat.prime_pow,padicValNat.eq_zero_of_not_dvd (by decide : ¬257∣255)]
  have exactVal : padicValNat 257 (2^s-1)=t+1 := by
    simpa [s,pow_mul,first,ub,Nat.add_comm] using lte
  have pp : 1<2^s := Nat.one_lt_pow sp.ne' (by decide)
  have nz : 2^s-1≠0 := by omega
  have d257 : 257^(t+1)∣2^s-1 := (padicValNat_dvd_iff_le nz).mpr exactVal.ge
  have euler := Nat.ModEq.pow_totient oddB.coprime_two_left
  have eq : 2^s ≡ 1 [MOD B] := by
    have sep : s=B.totient*(16*257^t) := by dsimp [s,u]; ring
    rw [sep,pow_mul]
    simpa using euler.pow (16*257^t)
  have dB : B∣2^s-1 := (Nat.modEq_iff_dvd' pp.le).mp eq.symm
  have cop := ((hz.coprime_iff_not_dvd.mpr free).pow_left (t+1))
  obtain ⟨A,prod⟩ := cop.mul_dvd_of_dvd_of_dvd d257 dB
  refine ⟨s,A,sp,?_,by omega,?_⟩
  · dsimp [s,u]
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left (257^t) (Nat.totient_le B)]
  · intro dv
    obtain ⟨k,hk⟩ := dv
    have more : 257^(t+1+1)∣2^s-1 := by
      refine ⟨B*k,?_⟩
      rw [prod,hk,pow_succ (n:=t+1)]
      ring
    have := (padicValNat_dvd_iff_le nz).mp more
    omega

end Fixed257PeriodWitness

namespace Fixed257LinearSpine
open Fixed257LinearArithmetic

theorem hits_of_totient {e B : ℕ} (oddB : Odd B) (free : ¬257∣B.totient) :
    Hits (257^e*B) := by
  have hz : Nat.Prime 257 := by norm_num
  intro M divM dv lo
  have nz : M≠0 := by
    intro eq
    rw [eq,zero_dvd_iff] at divM
    exact (Nat.mul_pos (by positivity) oddB.pos).ne' divM
  obtain ⟨v,A,freeA,mEq⟩ := Nat.exists_eq_pow_mul_and_not_dvd nz 257 (by decide)
  cases v with
  | zero => simp only [pow_zero,one_mul] at mEq; exact (freeA (mEq ▸ dv)).elim
  | succ t =>
    have divides : A∣257^e*B := (dvd_mul_left _ _).trans (mEq ▸ divM)
    have co := (hz.coprime_iff_not_dvd.mpr freeA).symm.pow_right e
    have ab := co.dvd_of_dvd_mul_left divides
    have oddA := Odd.of_dvd_nat oddB ab
    obtain ⟨s,a,sp,small,eq,unit⟩ := Fixed257PeriodWitness.witness t A oddA freeA
      (fun v => free (v.trans (Nat.totient_dvd_of_dvd ab)))
    rw [←mEq] at small eq
    obtain ⟨h,lh,upper,hit⟩ := Ceiling257Lift.recurring
      (by have := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) dv; omega) sp eq dv unit lo
    exact ⟨h,lh,by omega,hit⟩

theorem linear_bound {p cost M N e B : ℕ} (path : LargestChildPathBound.Path p cost)
    (prime : p.Prime) (oddM : Odd M) (divM : 257∣M) (oddB : Odd B)
    (free : ¬257∣B.totient) (factor : M*cost=257^e*B) (initial : M*p=2^N+1) :
    N≤28*(257^e*B) := by
  have big := Nat.le_of_dvd oddM.pos divM
  apply Fixed257LinearArithmetic.root_bound path prime (by omega) oddM factor.le initial divM
  rw [factor]
  exact hits_of_totient oddB free

end Fixed257LinearSpine
namespace LargestChildForest
open Finset

theorem totient_free {S : Finset ℕ} (pr : ∀r∈S,r.Prime)
    (free : ∀r∈S,¬257∣r-1) : ¬257∣(∏r∈S,r).totient := by
  have hz : Nat.Prime 257 := by norm_num
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ne ih =>
    have pa := pr a (mem_insert_self _ _)
    have pt (r) (mem : r∈T) := pr r (mem_insert_of_mem mem)
    have avoid : ¬a∣∏r∈T,r := by
      intro d
      obtain ⟨r,mem,dv⟩ := (pa.prime.dvd_finsetProd_iff _).mp d
      have same := (Nat.prime_dvd_prime_iff_eq pa (pt r mem)).mp dv
      exact ne (same ▸ mem)
    rw [Finset.prod_insert ne,Nat.totient_mul_of_prime_of_not_dvd pa avoid]
    exact fun d => (hz.dvd_mul.mp d).elim (free a (mem_insert_self _ _))
      (ih pt (fun r hr => free r (mem_insert_of_mem hr)))

theorem linear_prime_index_spine_bound {m e l : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (he : 0<e) (seed : (2^(8*m)+1).factorization 257=1)
    (om : Odd m) (hl : l.Prime) (dl : l∣m) :
    ∃ xs, Trace P (pick (factors P (primeFibre l))) xs ∧ xs.Pairwise (·>·) ∧
      xs.toFinset ⊆ Fixed257CanonicalFibre.descendants P (primeFibre l) ∧
      ((∀r∈sidePool P (primeFibre l) xs.toFinset, ¬257∣r-1) →
        8*l≤28*(257^e*(∏r∈sidePool P (primeFibre l) xs.toFinset,r))) := by
  classical
  obtain ⟨G,big,init⟩ := prime_index_forest hP bal he seed om hl dl
  obtain ⟨xs,t,desc,subset,root⟩ := actual_spine G big
  refine ⟨xs,t,desc,subset,?_⟩
  intro residues
  let R := sides (factors P (primeFibre l))
  let M := 257*(∏r∈R,r)
  have g : ∀r∈R,r∈P := fun _ hr => (mem_filter.mp (Finset.mem_of_mem_erase hr)).1
  have oddR := odd_product G g
  have hm : Odd M := (by decide : Odd 257).mul oddR
  have lb : 5≤M := by
    have h := Nat.mul_le_mul_left 257 oddR.pos
    dsimp [M]
    omega
  have nonempty : (factors P (primeFibre l)).Nonempty := by
    by_contra no
    have f := G.root_product
    rw [Finset.not_nonempty_iff_eq_empty.mp no,Finset.prod_empty] at f
    omega
  have prime := (hP _ (mem_filter.mp (pick_mem nonempty)).1).1
  let V := xs.toFinset
  let S := sidePool P (primeFibre l) V
  have sub (v) (hv : v∈V) := ((trace_properties G t).1 v (List.mem_toFinset.mp hv)).1
  have ordinary (r) (hr : r∈S) : r∈P := by
    rcases Finset.mem_union.mp hr with hs|hs
    · exact (mem_filter.mp (Finset.mem_of_mem_erase hs)).1
    · obtain ⟨v,_,h⟩ := Finset.mem_biUnion.mp hs
      exact (mem_filter.mp (Finset.mem_of_mem_erase h)).1
  let c := 1+∑p∈V,(p+1).factorization 257
  have factors_eq : M*(∏p∈V,multiplier P p) = 257^c*(∏r∈S,r) := by
    dsimp only [M,R,multiplier,c]
    rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,pow_add,pow_one,←side_product G sub]
    ac_rfl
  have initial : M*(pick (factors P (primeFibre l)))=2^(8*l)+1 := by
    dsimp only [M,R]
    rw [Nat.mul_assoc,←root,init]
  have height := Fixed257LinearSpine.linear_bound (path_of_trace G t) prime hm
    (dvd_mul_right 257 _) (odd_product G ordinary)
    (totient_free (fun r hr => (hP r (ordinary r hr)).1) residues) factors_eq initial
  exact height.trans (Nat.mul_le_mul_left 28 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (charge_cap G sub))))

end LargestChildForest
#print axioms LargestChildForest.linear_prime_index_spine_bound
