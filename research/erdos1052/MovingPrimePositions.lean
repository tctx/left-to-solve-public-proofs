import MovingPrimeFibres
import MixedBlindFibreCertificate

/-! Moving-source prime obstructions at a general dyadic position. -/
namespace MovingSizeFork
open Finset LargestChildForest
private def path (L h i : ℕ) := 2^(L-i)*257*h+1

def HitAt (L A : ℕ) := ∃j<L,∃p : ℕ,p.Prime ∧ p≠2 ∧ 2^j*p<(A-1)+2^j ∧ p∣(A-1)+2^j


private theorem not_one {L A} (hit : HitAt L A) : A≠1 := by
  rintro rfl
  obtain ⟨j,_,p,prime,odd,_,dv⟩ := hit
  exact odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp
    (prime.dvd_of_dvd_pow (by simpa using dv : p∣2^j)))

theorem fork {P : Finset ℕ} {F e A L : ℕ} (G : Forest P F e) (head : A∈P)
    (cut : HitAt L A) (one : A%257=1) (dyadic : 2^L∣A-1) :
    ∃v∈P,1<(children P v).card := by
  have div : 257∣A-1 := by clear * - one; omega
  obtain ⟨h,eq⟩ := (Nat.Coprime.pow_left L (by decide : Nat.Coprime 2 257)).mul_dvd_of_dvd_of_dvd dyadic div
  have top : A=path L h 0 := by clear * - eq one; dsimp [path]; omega
  have pos : 0<h := by
    by_contra! no
    have zero : h=0 := by omega
    exact (not_one cut) (by simpa [zero,path] using top)
  obtain ⟨stop,lt,p,prime,odd,small,hit⟩ := cut
  have prod : 2^stop*path L h stop=(A-1)+2^stop := by
    have exp : stop+(L-stop)=L := by omega
    calc
      2^stop*path L h stop=(2^stop*2^(L-stop))*257*h+2^stop := by dsimp [path]; ring
      _=(A-1)+2^stop := by rw [←pow_add,exp,eq]; try rfl
  rw [←prod] at hit
  have dv : p∣path L h stop := (prime.dvd_mul.mp hit).resolve_left (fun bad=>
    odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow bad)))
  have absent : ¬(path L h stop).Prime := by
    intro pr
    have same := (Nat.prime_dvd_prime_iff_eq prime pr).mp dv
    rw [←prod,same] at small
    exact (lt_irrefl _ small)
  rw [top] at head
  have last : path L h stop∉P := fun hp=>absent (G.ordinary _ hp).1
  have edges (i : ℕ) (hi : i<stop) : path L h i+1=2*path L h (i+1) := by
    have ep : L-i = L-(i+1)+1 := by omega
    dsimp [path]
    rw [ep,pow_succ]
    ring
  have odd (i : ℕ) (hi : i<stop) : Odd (path L h (i+1)) := by
    have ep : L-(i+1) = L-(i+2)+1 := by omega
    refine ⟨2^(L-(i+2))*257*h,?_⟩
    dsimp [path]
    rw [ep,pow_succ]
    ring
  have big (i : ℕ) (_ : i<stop) : 1<path L h (i+1) := by
    dsimp [path]
    have : 0<2^(L-(i+1))*257*h := by positivity
    omega
  have free (i : ℕ) (_ : i<stop) : ¬257∣path L h i+1 := by
    have dd : 257∣2^(L-i)*257*h := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    dsimp [path]
    omega
  obtain ⟨j,jlt,vis,p,hp,q,hq,pd,qd,ne⟩ := PrimeIndexFirstBranch.first_branch G (path L h) (fun _=>1)
    head last big odd (by simpa using edges) free
  exact ⟨_,vis j le_rfl,one_lt_card.mpr
    ⟨p,mem_filter.mpr ⟨hp,pd⟩,q,mem_filter.mpr ⟨hq,qd⟩,ne.ne⟩⟩

theorem two_leaves {P : Finset ℕ} {A e L : ℕ} (G : Forest P A e)
    (cut : HitAt L A) (one : A%257=1) (dyadic : 2^L∣A-1) :
    2≤(P.filter (fun p=>children P p=∅)).card := by
  classical
  let S := factors P A
  have prod : A=∏v∈S,v := G.root_product
  have nonempty : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,prod_empty] at prod
    exact (not_one cut) prod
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
end MovingSizeFork

namespace MovingPrimePositions
open private MixedCyclotomicEleven.two MixedCyclotomicEleven.expand_value from MixedCyclotomicValue
open Finset BinaryFibreFactorization LargestChildForest UniqueFactorizationMonoid

private theorem size {X Y p t F l : ℕ} (xpos : 1<X) (xy : X≤Y) (pbound : p≤X+1)
    (tbound : t+1<Y) (L : 3≤l) (eq : F*(Y+1)=Y^l+1) :
    t*p<(F-1)+t := by
  have castY : (0:ℤ)<Y := by exact_mod_cast (show 0<Y by omega)
  have tt : (t:ℤ)+1<Y := by exact_mod_cast tbound
  have gap : (0:ℤ)<(Y:ℤ)-t-1 := by omega
  have positive : (0:ℤ)<(Y:ℤ)*((Y:ℤ)+1)*((Y:ℤ)-t-1) := mul_pos (mul_pos castY (by omega)) gap
  have small : (Y*t+1)*(Y+1)<Y^3+1 := by
    exact_mod_cast (show ((Y:ℤ)*t+1)*(Y+1)<Y^3+1 by nlinarith [positive])
  have grow : Y^3≤Y^l := Nat.pow_le_pow_right (by omega) L
  have lt : Y*t+1<F := by
    by_contra! bad
    have no := Nat.mul_le_mul_right (Y+1) bad
    omega
  have a := Nat.mul_le_mul_right t xy
  have b := Nat.mul_le_mul_left t pbound
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm t X] at b
  omega

theorem hit {k l p h j : ℕ} (lp : l.Prime) (large : 2<l) (pp : p.Prime)
    (p2 : p≠2) (src : p∣257^(2^k)+1) (jt : j≤k+1) (pay : p∣(l-1)+2^j) :
    MovingSizeFork.HitAt (8+k) (fibre (257^(2^k)) (l^(h+1))) := by
  let X := (257:ℕ)^(2^k)
  let Y := X^(l^h)
  let F := fibre X (l^(h+1))
  have xbig : 1<X := Nat.one_lt_pow (by positivity) (by decide)
  have xy : X≤Y := Nat.le_self_pow (pow_ne_zero _ lp.ne_zero) _
  have pbound : p≤X+1 := Nat.le_of_dvd (by positivity) src
  have four : 4*2^j≤X := by
    calc
      4*2^j=2^(2+j) := by rw [pow_add]; rfl
      _≤2^(8*2^k) := Nat.pow_le_pow_right (by decide) (by have H:=Nat.lt_two_pow_self (n:=k); omega)
      _≤257^(2^k) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have tpos : 0<(2:ℕ)^j := by positivity
  have eq : F*(Y+1)=Y^l+1 := by
    have rad : radical (l^(h+1))=l := by simpa using radical_pow_of_prime lp.prime (n:=h+1) (Nat.succ_ne_zero h)
    have quot : l^(h+1)/l=l^h := by rw [pow_succ,Nat.mul_div_cancel _ lp.pos]
    dsimp only [F,Y]
    rw [fibre_radical _ (pow_pos lp.pos _),rad,quot]
    have fresh : ¬l∣2 := fun dv=>(show l≠2 by omega) ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).mp dv)
    have aux : MixedCyclotomicEleven.value (2*l) (X^(l^h))*(X^(l^h)+1)=(X^(l^h))^l+1 := by
      simpa only [MixedCyclotomicEleven.two] using MixedCyclotomicEleven.expand_value lp fresh (X^(l^h))
    exact aux
  have moving : F≡l [MOD p] := MovingSourceCollision.power_flat lp large src
  have Fpos : 0<F := (one_lt_fibre xbig (pow_pos lp.pos _)).trans' (by decide)
  have shift : F-1+2^j≡l-1+2^j [MOD p] := by
    apply Nat.ModEq.add_left_cancel' 1
    simpa only [←Nat.add_assoc,show 1+(F-1)=F by omega,show 1+(l-1)=l by omega] using moving.add_right (2^j)
  have pass : p∣F-1+2^j := Nat.modEq_zero_iff_dvd.mp (shift.trans (Nat.modEq_zero_iff_dvd.mpr pay))
  exact ⟨j,by omega,p,pp,p2,size xbig xy pbound (by omega) (by omega) eq,pass⟩

theorem leaf_pair {k l p h j c : ℕ} {T : Finset ℕ}
    (G : Forest T (fibre (257^(2^k)) (l^(h+1))) c)
    (hk : 3≤k) (lp : l.Prime) (large : 2<l) (pp : p.Prime)
    (p2 : p≠2) (src : p∣257^(2^k)+1) (jt : j≤k+1) (pay : p∣(l-1)+2^j) :
    2≤(T.filter (fun p=>children T p=∅)).card := by
  have big := Nat.one_lt_pow (Nat.succ_ne_zero h) lp.one_lt
  have odd := (lp.odd_of_ne_two (by omega)).pow (n:=h+1)
  exact MovingSizeFork.two_leaves G (hit lp large pp p2 src jt pay)
    (OddFibreResidues.common hk big odd).1 (MixedBlindFibreBudget.dyadic_fibre odd big k)

def charged (k l : ℕ) : Prop := l%315≠1 ∨ ∃p j : ℕ,p.Prime ∧ p≠2 ∧ p∣257^(2^k)+1 ∧
  j≤k+1 ∧ p∣(l-1)+2^j

noncomputable def chargedPrimes (k u : ℕ) : Finset ℕ := by
  classical
  exact u.primeFactors.filter (charged k)

theorem budget {a k u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hk : 19≤k) (hu : Odd u) :
    u.divisors.card+1+(∑q∈chargedPrimes k u,u.factorization q)≤
      (P.filter (fun p=>children P p=∅)).card := by
  classical
  apply MixedFibreLeafCensus.sum_prime_powers pr bal seed (by omega) hu (filter_subset _ _)
  intro q hq i hi T c G
  obtain ⟨mem,move⟩ := mem_filter.mp hq
  obtain ⟨qp,dv,uz⟩ := Nat.mem_primeFactors.mp mem
  have odd : q≠2 := by intro eq; subst q; obtain ⟨t,ht⟩:=hu; omega
  rcases move with old|⟨p,j,pp,p2,src,cut,hit⟩
  · change Forest T (MixedCyclotomicEleven.value (2*q^(i+1)) (257^(2^k))) c at G
    rw [pow_succ',←Nat.mul_assoc] at G
    exact PrimePower315Leaves.two_leaves i G qp odd hk old
  · have two := qp.two_le
    exact leaf_pair G (by omega) qp (by omega) pp p2 src cut hit

#print axioms budget
#print axioms leaf_pair
end MovingPrimePositions
