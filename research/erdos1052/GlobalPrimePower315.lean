import Singleton315
import LocalDivisorFibreCensus

/-! Modular singleton obstructions persist on every prime-power label for
all odd prime indices. The power coordinate is unbounded. -/
namespace PrimePower315Values
open MixedCyclotomicEleven
open private MixedCyclotomicEleven.expand_value MixedCyclotomicEleven.two from MixedCyclotomicValue
open private Singleton315Values.squareRem Singleton315Values.squareRem_eq from Singleton315Values

private def Rows (p d : ℕ) (roots : List ℕ) : Prop :=
  Singleton315Values.squareRem p 19∈roots ∧
  ∀x : Fin p,x.val∈roots → (x.val*x.val)%p∈roots ∧ x.val^d%p=1 ∧
    ∀i j : Fin d,x.val^i.val%p=x.val^j.val%p → i.val=j.val

private theorem r11 : Rows 11 5 [3,4,5,9] := by unfold Rows; decide +kernel
private theorem r19 : Rows 19 9 [5,6,17,4,16,9] := by unfold Rows; decide +kernel
private theorem r29 : Rows 29 7 [16,24,25] := by unfold Rows; decide +kernel

private theorem distinguish {p d k q t F : ℕ} {roots : List ℕ}
    (pp : 1<p) (dd : 1<d) (hk : 19≤k) (rows : Rows p d roots)
    (cop : Nat.Coprime d q) (move : q%d≠1)
    (prod : F*((257^(2^k))^(q^t)+1)=((257^(2^k))^(q^t))^q+1) : F%p≠1 := by
  let B := (257:ℕ)^(2^k)
  let x : Fin p := ⟨B%p,Nat.mod_lt _ (by omega)⟩
  have all (m : ℕ) (hm : 19 ≤ m) : Singleton315Values.squareRem p m∈roots := by
    induction m,hm using Nat.le_induction with
    | base => exact rows.1
    | succ m hm ih =>
      have lt : Singleton315Values.squareRem p m<p := by
        rw [Singleton315Values.squareRem_eq]; exact Nat.mod_lt _ (by omega)
      exact (rows.2 ⟨_,lt⟩ ih).1
  have known := rows.2 x (by simpa only [x,B,Singleton315Values.squareRem_eq] using all k hk)
  have per : B^d ≡ 1 [MOD p] := by
    have hx := (Nat.mod_modEq B p).symm.pow d
    exact hx.trans (by change x.val^d%p=1%p; simpa [Nat.mod_eq_of_lt pp] using known.2.1)
  have reduce (w : ℕ) : B^w ≡ x.val^(w%d) [MOD p] := by
    have per' := (per.pow (w/d)).mul_left (B^(w%d))
    have small : B^w ≡ B^(w%d) [MOD p] := by
      simpa only [←pow_mul,←pow_add,one_pow,mul_one,Nat.mod_add_div] using per'
    exact small.trans ((Nat.mod_modEq B p).symm.pow _)
  intro bad
  have eqF : F ≡ 1 [MOD p] := by simpa [Nat.ModEq,Nat.mod_eq_of_lt pp] using bad
  have eq : (B^(q^t))^q+1 ≡ B^(q^t)+1 [MOD p] := by
    rw [←prod]
    simpa using eqF.mul_right (B^(q^t)+1)
  have same : B^(q^t*q) ≡ B^(q^t) [MOD p] := by
    simpa only [pow_mul] using Nat.ModEq.add_right_cancel' 1 eq
  have finite := (reduce (q^t*q)).symm.trans (same.trans (reduce (q^t)))
  have em := known.2.2 ⟨_,Nat.mod_lt (q^t*q) (by omega)⟩ ⟨_,Nat.mod_lt (q^t) (by omega)⟩ finite
  have exp : q^t*q ≡ q^t*1 [MOD d] := by simpa only [Nat.mul_one,Nat.ModEq] using em
  have one := Nat.ModEq.cancel_left_of_coprime (cop.pow_right t).gcd_eq_one exp
  exact move (by simpa [Nat.ModEq,Nat.mod_eq_of_lt dd] using one)

theorem mod_cut {q k : ℕ} (prime : q.Prime) (odd : q≠2) (hk : 19≤k)
    (move : q%315≠1) (t : ℕ) :
    let F := value ((2*q)*q^t) (257^(2^k))
    F%11≠1 ∨ F%19≠1 ∨ F%29≠1 := by
  let B := (257:ℕ)^(2^k)
  let F := value ((2*q)*q^t) B
  have fresh : ¬q∣2 := fun d=>odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d)
  have prod : F*(B^(q^t)+1)=(B^(q^t))^q+1 := by
    rw [show F=value (2*q) (B^(q^t)) from power_index prime (dvd_mul_left _ _) t B]
    simpa only [MixedCyclotomicEleven.two] using MixedCyclotomicEleven.expand_value prime fresh (B^(q^t))
  change F%11≠1 ∨ F%19≠1 ∨ F%29≠1
  have cp {m : ℕ} (pr : m.Prime) (neq : q≠m) : Nat.Coprime m q :=
    (prime.coprime_iff_not_dvd.mpr (fun h=>neq ((Nat.prime_dvd_prime_iff_eq prime pr).mp h))).symm
  by_cases five : q=5
  · exact Or.inr (Or.inl (distinguish (by decide) (by decide) hk r19
      (by rw [five]; decide) (by rw [five]; decide) prod))
  · by_cases a : q%5=1
    · by_cases b : q%9=1
      · have c : q%7≠1 := by
          intro z
          have test : ∀r : Fin 315,r.val%5=1 → r.val%9=1 → r.val%7=1 → r.val=1 := by decide +kernel
          apply move
          apply test ⟨q%315,Nat.mod_lt _ (by decide)⟩
          · simpa only [Nat.mod_mod_of_dvd _ (by decide : 5∣315)] using a
          · simpa only [Nat.mod_mod_of_dvd _ (by decide : 9∣315)] using b
          · simpa only [Nat.mod_mod_of_dvd _ (by decide : 7∣315)] using z
        exact Or.inr (Or.inr (distinguish (by decide) (by decide) hk r29
          (cp (by decide : Nat.Prime 7) (by intro h; rw [h] at a; contradiction)) c prod))
      · exact Or.inr (Or.inl (distinguish (by decide) (by decide) hk r19
          (show Nat.Coprime 9 q from (cp (by decide : Nat.Prime 3) (by intro h; rw [h] at a; contradiction)).pow_left 2) b prod))
    · exact Or.inl (distinguish (by decide) (by decide) hk r11
        (cp (by decide : Nat.Prime 5) five) a prod)

#print axioms mod_cut
end PrimePower315Values

/-! All powers of an odd prime label fork unless the prime is
one modulo 315. The missing dyadic position modulo 29 has a forbidden child. -/
namespace PrimePower315Leaves
open Finset LargestChildForest MixedCyclotomicEleven Polynomial
open private Singleton315Forest.path from Singleton315
open private Singleton315Leaves.castValue from Singleton315
open private MixedCyclotomicEleven.expand_value MixedCyclotomicEleven.two from MixedCyclotomicValue

private theorem closure {P : Finset ℕ} {A e p r : ℕ} (G : Forest P A e) (hp : p∈P)
    (pr : r.Prime) (r2 : r≠2) (r257 : r≠257) (div : r∣p+1) : r∈P := by
  rw [G.shift_product p hp] at div
  rcases pr.dvd_mul.mp div with a|b
  · rcases pr.dvd_mul.mp a with t|v
    · exact False.elim (r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t)))
    · exact False.elim (r257 ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp
        (pr.dvd_of_dvd_pow v)))
  · obtain ⟨s,hs,rs⟩ := (pr.prime.dvd_finsetProd_iff id).mp b
    have mem := (mem_filter.mp hs).1
    have eq := (Nat.prime_dvd_prime_iff_eq pr (G.ordinary _ mem).1).mp rs
    simpa only [eq] using mem

private theorem forbidden {P : Finset ℕ} {A e : ℕ} (G : Forest P A e) : 29∉P := by
  intro bad
  have h3 := closure G bad (by decide : Nat.Prime 3) (by decide) (by decide) (by decide)
  have h5 := closure G bad (by decide : Nat.Prime 5) (by decide) (by decide) (by decide)
  have eq := G.owner 3 h3 29 bad 5 h5 (by decide) (by decide)
  omega

private theorem extra_fork {P : Finset ℕ} {A e : ℕ} (G : Forest P A e) (head : A∈P)
    (miss : A%29=15) (one : A%257=1) (dyadic : 134217728∣A-1) :
    ∃v∈P,1<(children P v).card := by
  have div : 257∣A-1 := by clear * - one; omega
  obtain ⟨h,eq⟩ := (by decide : Nat.Coprime 134217728 257).mul_dvd_of_dvd_of_dvd dyadic div
  have top : A=Singleton315Forest.path h 0 := by clear * - eq one; dsimp [Singleton315Forest.path]; omega
  rw [top] at miss head
  have pos : 0<h := by
    by_contra! neg
    have hz : h=0 := by omega
    simp [Singleton315Forest.path,hz] at miss
  let x := Singleton315Forest.path h
  have hit : 29∣x 26+1 := by
    have checked : ∀r : Fin 29,Singleton315Forest.path r 0%29=15 →
        (Singleton315Forest.path r 26+1)%29=0 := by decide +kernel
    have mz : Singleton315Forest.path (h%29) 0%29=15 := by
      simpa only [Singleton315Forest.path,Nat.add_mod,Nat.mul_mod,Nat.mod_mod] using miss
    have z := checked ⟨h%29,Nat.mod_lt _ (by decide)⟩ mz
    apply Nat.dvd_of_mod_eq_zero
    simpa only [x,Singleton315Forest.path,Nat.add_mod,Nat.mul_mod,Nat.mod_mod] using z
  have last : x 26∉P := fun hp=>forbidden G (closure G hp (by decide : Nat.Prime 29)
    (by decide) (by decide) hit)
  have edge (i : ℕ) (hi : i<26) : x i+1=2*x (i+1) := by
    have ep : 27-i = 27-(i+1)+1 := by omega
    dsimp [x,Singleton315Forest.path]
    rw [ep,pow_succ]
    ring
  have odd (i : ℕ) (hi : i<26) : Odd (x (i+1)) := by
    have ep : 27-(i+1) = 26-(i+1)+1 := by omega
    refine ⟨2^(26-(i+1))*257*h,?_⟩
    dsimp [x,Singleton315Forest.path]
    rw [ep,pow_succ]
    ring
  have big (i : ℕ) (_ : i<26) : 1<x (i+1) := by
    dsimp [x,Singleton315Forest.path]
    have : 0<2^(27-(i+1))*257*h := by positivity
    omega
  have free (i : ℕ) (_ : i<26) : ¬257∣x i+1 := by
    have dd : 257∣2^(27-i)*257*h := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    dsimp [x,Singleton315Forest.path]
    omega
  obtain ⟨j,jlt,vis,p,hp,q,hq,pd,qd,ne⟩ := PrimeIndexFirstBranch.first_branch G x (fun _=>1)
    head last big odd (by simpa using edge) free
  exact ⟨_,vis j le_rfl,one_lt_card.mpr
    ⟨p,mem_filter.mpr ⟨hp,pd⟩,q,mem_filter.mpr ⟨hq,qd⟩,ne.ne⟩⟩

private theorem forest {P : Finset ℕ} {A e : ℕ} (G : Forest P A e)
    (cut : A%11≠1 ∨ A%19≠1 ∨ A%29≠1) (one : A%257=1) (dyadic : 134217728∣A-1) :
    2≤(P.filter (fun p=>children P p=∅)).card := by
  by_cases miss : A%29=15
  · classical
    let S := factors P A
    have prod : A=∏v∈S,v := G.root_product
    have nonempty : S.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn,prod_empty] at prod
      omega
    have bound := RepeatedBaseElevenFork.roots_and_forks_le_leaves G
    change S.card+_≤_ at bound
    by_cases many : 1<S.card
    · omega
    have oneRoot : S.card=1 := by have := card_pos.mpr nonempty; omega
    obtain ⟨w,hw⟩ := card_eq_one.mp oneRoot
    have aw : A=w := by simpa [hw] using prod
    have mem : w∈S := hw ▸ mem_singleton_self _
    obtain ⟨v,hv,hfork⟩ := extra_fork G (aw ▸ (mem_filter.mp mem).1) miss one dyadic
    have positive : 0<(P.filter (fun p=>1<(children P p).card)).card := card_pos.mpr
      ⟨v,mem_filter.mpr ⟨hv,hfork⟩⟩
    omega
  · apply Singleton315Forest.two_leaves G _ one dyadic
    exact cut.imp_right (Or.imp_right (fun x=>⟨x,miss⟩))

theorem two_leaves {q k e : ℕ} {P : Finset ℕ} (t : ℕ)
    (G : Forest P (value ((2*q)*q^t) (257^(2^k))) e) (prime : q.Prime) (odd : q≠2)
    (hk : 19≤k) (move : q%315≠1) :
    2≤(P.filter (fun p=>children P p=∅)).card := by
  let B := (257:ℕ)^(2^k)
  let X := B^(q^t)
  let F := value ((2*q)*q^t) B
  have fresh : ¬q∣2 := fun d=>odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d)
  have baseOne : value (2*q) 1=1 := by
    have h := MixedCyclotomicEleven.expand_value prime fresh 1
    simp only [MixedCyclotomicEleven.two,one_pow] at h
    omega
  have fv : F=value (2*q) X := power_index prime (dvd_mul_left _ _) t B
  have prod : F*(X+1)=X^q+1 := by
    rw [fv]
    simpa only [MixedCyclotomicEleven.two] using MixedCyclotomicEleven.expand_value prime fresh X
  have bz : B ≡ 0 [MOD 257] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 257 (by positivity))
  have xz : X ≡ 0 [MOD 257] := by simpa [X,zero_pow (pow_ne_zero _ prime.ne_zero)] using bz.pow (q^t)
  have xq : X^q ≡ 0 [MOD 257] := by simpa [zero_pow prime.ne_zero] using xz.pow q
  have fz : F%257=1 := by
    have h := ((xz.add_right 1).mul_left F).symm.trans (prod ▸ xq.add_right 1)
    simpa only [Nat.zero_add,Nat.mul_one,Nat.ModEq] using h
  have xd : X ≡ 1 [MOD 134217728] := by
    simpa only [X,B,one_pow] using (Singleton315Values.big_dyadic hk).pow (q^t)
  have bd : (X:ZMod 134217728)=1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr xd
  have castF : ((F:ℕ):ZMod 134217728)=1 := by
    rw [fv,Singleton315Leaves.castValue _ _ _ (Nat.one_le_pow (q^t) B (by dsimp [B]; positivity)),bd]
    have s := Singleton315Leaves.castValue (2*q) 1 134217728 (by decide)
    simpa only [baseOne,Nat.cast_one] using s.symm
  have f2 : F%134217728=1 := (ZMod.natCast_eq_natCast_iff _ _ _).mp castF
  have fd : 134217728∣F-1 := by clear * - f2; omega
  exact forest G (PrimePower315Values.mod_cut prime odd hk move t) fz fd

#print axioms two_leaves
end PrimePower315Leaves

/-! Under the repeated-257 Euler balance at valuation k≥19, every prime
factor of the odd multiplier outside the class 1 modulo 315 contributes
its full multiplicity to the lower bound on the number of ordinary leaves. -/
namespace GlobalPrimePower315
open Finset LargestChildForest MixedCyclotomicEleven

theorem budget {a k u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 19≤k) (hu : Odd u) :
    u.divisors.card+1+(∑q∈u.primeFactors.filter (fun q=>q%315≠1),u.factorization q)≤
      (P.filter (fun p=>children P p=∅)).card := by
  apply MixedFibreLeafCensus.sum_prime_powers pr bal seed (by omega) hu (filter_subset _ _)
  intro q hq i _ T c G
  obtain ⟨mem,move⟩ := mem_filter.mp hq
  obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp mem
  have odd : q≠2 := by intro eq; subst q; obtain ⟨t,ht⟩:=hu; omega
  change Forest T (value (2*q^(i+1)) (257^(2^k))) c at G
  rw [pow_succ',←Nat.mul_assoc] at G
  exact PrimePower315Leaves.two_leaves i G prime odd hk move

#print axioms budget
end GlobalPrimePower315
