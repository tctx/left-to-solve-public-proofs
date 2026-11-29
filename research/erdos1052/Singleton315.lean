import PrimePowerElevenForest
import RepeatedBaseElevenFork
import Singleton315Values
import MixedCyclotomicIndexDensity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-! Early dyadic vertices force branching modulo 11, 19 and 29.
Only one additional starting residue modulo 29 can miss the first
27 dyadic vertices. The result is independent of the 257 charge. -/
namespace Singleton315Forest
open Finset LargestChildForest

def obstruction (A : ℕ) : Prop := A%11≠1 ∨ A%19≠1 ∨ (A%29≠1 ∧ A%29≠15)
private def path (h i : ℕ) := 2^(27-i)*257*h+1
private theorem tables :
    (∀r : Fin 11,path r 0%11≠1 → ∃j : Fin 27,path r j%11=0) ∧
    (∀r : Fin 19,path r 0%19≠1 → ∃j : Fin 27,path r j%19=0) ∧
    (∀r : Fin 29,path r 0%29≠1 → path r 0%29≠15 → ∃j : Fin 27,path r j%29=0) := by
  decide +kernel

private theorem reduced (h i p : ℕ) : path (h%p) i ≡ path h i [MOD p] :=
  ((Nat.mod_modEq h p).mul_left (2^(27-i)*257)).add_right 1

private theorem bad_endpoint {h : ℕ} (pos : 0<h) (cut : obstruction (path h 0)) :
    ∃j<27,¬(path h j).Prime := by
  have lift (p : ℕ) (prime : p.Prime) (small : p≤29)
      (hit : ∃j : Fin 27,path (h%p) j%p=0) : ∃j<27,¬(path h j).Prime := by
    obtain ⟨j,hj⟩ := hit
    have div := Nat.dvd_of_mod_eq_zero ((reduced h j p).symm.trans (show path (h%p) j≡0 [MOD p] by simpa [Nat.ModEq] using hj))
    refine ⟨j,j.isLt,?_⟩
    intro pr
    have eq := (Nat.prime_dvd_prime_iff_eq prime pr).mp div
    have ld : 257∣2^(27-(j:ℕ))*257*h := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have le := Nat.le_of_dvd (show 0<2^(27-(j:ℕ))*257*h by positivity) ld
    dsimp [path] at eq
    omega
  rcases cut with h11|h19|⟨h29,e29⟩
  · apply lift 11 (by decide) (by decide)
    exact tables.1 ⟨_,Nat.mod_lt h (by decide)⟩ (fun z=>h11 ((show path h 0%11=path (h%11) 0%11 from (reduced h 0 11).symm).trans z))
  · apply lift 19 (by decide) (by decide)
    exact tables.2.1 ⟨_,Nat.mod_lt h (by decide)⟩ (fun z=>h19 ((show path h 0%19=path (h%19) 0%19 from (reduced h 0 19).symm).trans z))
  · apply lift 29 (by decide) (by decide)
    exact tables.2.2 ⟨_,Nat.mod_lt h (by decide)⟩ (fun z=>h29 ((show path h 0%29=path (h%29) 0%29 from (reduced h 0 29).symm).trans z))
      (fun z=>e29 ((show path h 0%29=path (h%29) 0%29 from (reduced h 0 29).symm).trans z))

theorem fork {P : Finset ℕ} {F e A : ℕ} (G : Forest P F e) (head : A∈P)
    (cut : obstruction A) (one : A%257=1) (dyadic : 134217728∣A-1) :
    ∃v∈P,1<(children P v).card := by
  have div : 257∣A-1 := by omega
  obtain ⟨h,eq⟩ := (by decide : Nat.Coprime 134217728 257).mul_dvd_of_dvd_of_dvd dyadic div
  have top : A=path h 0 := by dsimp [path]; norm_num; omega
  rw [top] at cut head
  have pos : 0<h := by
    by_contra! bad
    have zero : h=0 := by omega
    simp [zero,path,obstruction] at cut
  obtain ⟨stop,lt,absent⟩ := bad_endpoint pos cut
  have last : path h stop∉P := fun hp=>absent (G.ordinary _ hp).1
  have edges (i : ℕ) (hi : i<stop) : path h i+1=2*path h (i+1) := by
    have ep : 27-i = 27-(i+1)+1 := by omega
    dsimp [path]
    rw [ep,pow_succ]
    ring
  have odd (i : ℕ) (hi : i<stop) : Odd (path h (i+1)) := by
    have ep : 27-(i+1) = 26-(i+1)+1 := by omega
    refine ⟨2^(26-(i+1))*257*h,?_⟩
    dsimp [path]
    rw [ep,pow_succ]
    ring
  have big (i : ℕ) (_ : i<stop) : 1<path h (i+1) := by
    dsimp [path]
    have : 0<2^(27-(i+1))*257*h := by positivity
    omega
  have free (i : ℕ) (_ : i<stop) : ¬257∣path h i+1 := by
    have dd : 257∣2^(27-i)*257*h := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    dsimp [path]
    omega
  obtain ⟨j,jlt,vis,p,hp,q,hq,pd,qd,ne⟩ := PrimeIndexFirstBranch.first_branch G (path h) (fun _=>1)
    head last big odd (by simpa using edges) free
  exact ⟨_,vis j le_rfl,one_lt_card.mpr
    ⟨p,mem_filter.mpr ⟨hp,pd⟩,q,mem_filter.mpr ⟨hq,qd⟩,ne.ne⟩⟩

theorem two_leaves {P : Finset ℕ} {A e : ℕ} (G : Forest P A e)
    (cut : obstruction A) (one : A%257=1) (dyadic : 134217728∣A-1) :
    2≤(P.filter (fun p=>children P p=∅)).card := by
  classical
  let S := factors P A
  have prod : A=∏v∈S,v := G.root_product
  have nonempty : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,prod_empty] at prod
    simpa [prod,obstruction] using cut
  have bound := RepeatedBaseElevenFork.roots_and_forks_le_leaves G
  change S.card+_≤_ at bound
  by_cases many : 1<S.card
  · omega
  have oneRoot : S.card=1 := by have := card_pos.mpr nonempty; omega
  obtain ⟨w,hw⟩ := card_eq_one.mp oneRoot
  have aw : A=w := by simpa [hw] using prod
  have mem : w∈S := hw ▸ mem_singleton_self _
  obtain ⟨v,hv,hfork⟩ := fork G (aw ▸ (mem_filter.mp mem).1) cut one dyadic
  have positive : 0<(P.filter (fun p=>1<(children P p).card)).card := card_pos.mpr
    ⟨v,mem_filter.mpr ⟨hv,hfork⟩⟩
  omega

#print axioms two_leaves
end Singleton315Forest

/-! A prime divisor label with just one ordinary leaf must be 1 modulo
315 on the valuation-at-least-19 repeated-source branch. -/
namespace Singleton315Leaves
open Polynomial Finset LargestChildForest MixedCyclotomicEleven
open private MixedCyclotomicEleven.expand_value MixedCyclotomicEleven.two from MixedCyclotomicValue

private theorem castValue (n x m : ℕ) (hx : 1≤x) :
    ((value n x:ℕ):ZMod m)=(cyclotomic n (ZMod m)).eval (x:ZMod m) := by
  have h := cyclotomic.eval_apply (x:ℤ) n (Int.castRingHom (ZMod m))
  simp only [Int.coe_castRingHom,Int.cast_natCast] at h
  have nn := cyclotomic_nonneg n (by exact_mod_cast hx : (1:ℤ)≤x)
  rw [value,←Int.cast_natCast,Int.natAbs_of_nonneg nn,←h]

theorem two_leaves {q k e : ℕ} {P : Finset ℕ}
    (G : Forest P (value (2*q) (257^(2^k))) e) (prime : q.Prime) (odd : q≠2)
    (hk : 19≤k) (move : q%315≠1) :
    2≤(P.filter (fun p=>children P p=∅)).card := by
  let B := (257:ℕ)^(2^k)
  let F := value (2*q) B
  have fresh : ¬q∣2 := fun d=>odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d)
  have baseOne : value (2*q) 1=1 := by
    have h := MixedCyclotomicEleven.expand_value prime fresh 1
    simp only [MixedCyclotomicEleven.two,one_pow] at h
    omega
  have prod : F*(B+1)=B^q+1 := by
    simpa only [F,MixedCyclotomicEleven.two] using MixedCyclotomicEleven.expand_value prime fresh B
  have bz : B ≡ 0 [MOD 257] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 257 (by positivity))
  have bq : B^q ≡ 0 [MOD 257] := by simpa [zero_pow prime.ne_zero] using bz.pow q
  have fz : F%257=1 := by
    have h := ((bz.add_right 1).mul_left F).symm.trans (prod ▸ bq.add_right 1)
    simpa only [Nat.zero_add,Nat.mul_one,Nat.ModEq] using h
  have bd : (B:ZMod 134217728)=1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (Singleton315Values.big_dyadic hk)
  have castF : ((F:ℕ):ZMod 134217728)=1 := by
    calc
      _ = (cyclotomic (2*q) (ZMod 134217728)).eval (B:ZMod 134217728) :=
        castValue _ _ _ (Nat.one_le_pow (2^k) 257 (by decide))
      _ = (cyclotomic (2*q) (ZMod 134217728)).eval (1:ZMod 134217728) := by rw [bd]
      _ = ((value (2*q) 1:ℕ):ZMod 134217728) := by simpa only [Nat.cast_one] using
        (castValue (2*q) 1 134217728 (by decide)).symm
      _ = _ := by rw [baseOne,Nat.cast_one]
  have f2 : F%134217728=1 := (ZMod.natCast_eq_natCast_iff _ _ _).mp castF
  have fd : 134217728∣F-1 := by clear * - f2; omega
  exact Singleton315Forest.two_leaves G (Singleton315Values.mod_cut prime odd hk move) fz fd

#print axioms two_leaves
end Singleton315Leaves
