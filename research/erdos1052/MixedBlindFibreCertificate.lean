import MixedSevenUnion
import MixedNineteenExact

/-! An arbitrary odd prime divisor at one of a prescribed number of dyadic positions
forces a fork, when it is smaller than that position's uniform lower bound. -/
namespace MixedFiniteFork
open Finset LargestChildForest
private def path (L h i : ℕ) := 2^(L-i)*257*h+1

def HitAt (L A : ℕ) := ∃j<L,∃p : ℕ,p.Prime ∧ p≠2 ∧ p<2^(L-j)*257+1 ∧ p∣(A-1)+2^j

abbrev Hit := HitAt 27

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
    have bigger : 2^(L-stop)*257≤2^(L-stop)*257*h := Nat.le_mul_of_pos_right _ pos
    dsimp only [path] at same
    omega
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
end MixedFiniteFork

/- The mixed divisor 19 times 71, which escapes all three tests modulo
11, 19, 29, always meets an odd prime at a controlled dyadic position. -/
namespace MixedBlindFinite
open Finset LargestChildForest MixedCyclotomicEleven BinaryFibreFactorization
open private Singleton315Values.squareRem Singleton315Values.squareRem_eq from Singleton315Values

def modulus : ℕ := 6452167
private def phases : Array ℕ := #[2397108,1041973,1591639,377111,493474,5353929,3770833,5566128,4141963,3544226,1119619,343900,5441057,4023117,3006845,4940941,1443923,5550718,5031120,1157217,3924239,211374,4163568,3325044,404096,2134780,3957294,5137730,2704210,1141807,4813396,4276532,516021,3192518,5578774,1436707,1354545,2331569,5217581,728819,2486486,4261122,1405178,805509,1931227,1304181,77056,1633496,2614832,4374825,4999857,3848134,5530435,790099,2820384,5369339,2881676,1500970,1337343,3676752,2397108,1041973,1591639,377111,493474,5353929,3770833,5566128,4141963,3544226,1119619,343900,5441057,4023117,3006845,4940941,1443923,5550718,5031120,1157217,3924239,211374]
private def hits : Array (ℕ × ℕ) := #[(23, 3),(53, 10),(53, 16),(67, 1),(23, 5),(23, 6),(53, 2),(53, 21),(53, 26),(79, 10),(53, 25),(53, 10),(53, 31),(53, 10),(53, 16),(23, 6),(67, 11),(67, 41),(53, 2),(53, 21),(53, 26),(53, 47),(53, 25),(53, 10),(53, 31),(53, 10),(53, 16),(53, 45),(53, 48),(53, 44),(53, 2),(53, 21),(53, 26),(53, 47),(53, 25),(53, 10),(53, 31),(53, 10),(53, 16),(53, 45),(53, 48),(53, 44),(53, 2),(53, 21),(53, 26),(53, 47),(53, 25),(53, 10),(53, 31),(53, 10),(53, 16),(53, 45),(53, 48),(53, 44),(53, 2),(53, 21),(53, 26),(53, 47),(53, 25),(53, 10),(53, 31),(53, 10),(53, 16),(53, 45),(53, 48),(53, 44),(53, 2),(53, 21),(53, 26),(53, 47),(53, 25),(53, 10),(53, 31),(53, 10),(53, 16),(53, 45),(53, 48),(53, 44),(53, 2),(53, 21),(53, 26),(53, 47)]
private def advance (i : Fin 82) : Fin 82 := if i.val=81 then 22 else i+1
private def idx : ℕ→Fin 82
  | 0 => 0
  | t+1 => advance (idx t)
private def width (i : Fin 82) := min (i.val+27) 49
private def phase (v : Fin 82) := phases[v.val]!
private def witness (v : Fin 82) := hits[v.val]!
private theorem shift : ∀v : Fin 82,(phase v*phase v)%modulus=phase (advance v) := by decide +kernel
private theorem width_le (t : ℕ) : width (idx t)≤27+t := by
  induction t with
  | zero => decide
  | succ t ih =>
    have h := (by decide +kernel : ∀i : Fin 82,width (advance i)≤width i+1) (idx t)
    change width (advance (idx t))≤27+(t+1)
    omega
private theorem phase_eq (k : ℕ) : (257:ℕ)^(2^(19+k))%modulus=phase (idx k) := by
  rw [←Singleton315Values.squareRem_eq]
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    change (Singleton315Values.squareRem modulus (19+k)*Singleton315Values.squareRem modulus (19+k))%modulus=phase (advance (idx k))
    rw [ih,shift]

private def den (x : ℕ) := (x^19+1)*(x^71+1)
private def num (x : ℕ) := (x^(19*71)+1)*(x+1)

private def orderBound (p : ℕ) : ℕ :=
  if p=53 then 13 else if p=23 then 11 else if p=67 then 33 else 39

private theorem reduce {x p t : ℕ} (period : x^t≡1 [MOD p]) (n : ℕ) : x^n≡x^(n%t) [MOD p] := by
  calc
    x^n=x^(n%t)*(x^t)^(n/t) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
    _≡x^(n%t) [MOD p] := by simpa only [one_pow,mul_one] using (period.pow (n/t)).mul_left (x^(n%t))

private theorem table : ∀s : Fin 82,
    let (p,j) := witness s
    let x := phase s%p
    j<width s ∧ p.Prime ∧ p≠2 ∧ p<2^(width s-j)*257+1 ∧ p∣modulus ∧ 429%orderBound p=0 ∧ x^(orderBound p)%p=1 ∧ den x%p≠0 ∧
      (num x+(2^j-1)*den x)%p=0 := by decide +kernel

theorem hit {q r : ℕ} (qp : q.Prime) (rp : r.Prime) (hq : q%429=19) (hr : r%429=71)
    (k : ℕ) : MixedFiniteFork.HitAt (27+k) (fibre (257^(2^(19+k))) (q*r)) := by
  let F := fibre (257^(2^(19+k))) (q*r)
  let X := (257:ℕ)^(2^(19+k))
  let s := idx k
  let p := (witness s).1
  let j := (witness s).2
  let x := phase s%p
  have facts : j<width s ∧ p.Prime ∧ p≠2 ∧ p<2^(width s-j)*257+1 ∧ p∣modulus ∧ 429%orderBound p=0 ∧ x^(orderBound p)%p=1 ∧ den x%p≠0 ∧
      (num x+(2^j-1)*den x)%p=0 := table s
  obtain ⟨lt,prime,odd,small,dv,orderDv,rootPower,unit,zero⟩ := facts
  have top : X ≡ phase s [MOD modulus] := by
    change X%modulus=phase s%modulus
    rw [←phase_eq k,Nat.mod_mod]
  have fx : X ≡ x [MOD p] := (top.of_dvd dv).trans (Nat.mod_modEq (phase s) p).symm
  have period : x^429≡1 [MOD p] := by
    obtain ⟨w,hw⟩ := Nat.dvd_of_mod_eq_zero orderDv
    have root : x^(orderBound p)≡1 [MOD p] := by
      change x^(orderBound p)%p=1%p
      rwa [Nat.mod_eq_of_lt prime.one_lt]
    rw [hw,pow_mul]
    simpa using root.pow w
  have powQ := (fx.pow q).trans (reduce period q)
  have powR := (fx.pow r).trans (reduce period r)
  have powQR := (fx.pow (q*r)).trans (reduce period (q*r))
  have hqr : (q*r)%429=(19*71)%429 := by rw [Nat.mul_mod,hq,hr]
  rw [hq] at powQ
  rw [hr] at powR
  rw [hqr] at powQR
  have rawQR := (reduce period (19*71)).symm
  have productPower := powQR.trans rawQR
  have denEq : (X^q+1)*(X^r+1) ≡ den x [MOD p] := (powQ.add_right 1).mul (powR.add_right 1)
  have numEq : (X^(q*r)+1)*(X+1) ≡ num x [MOD p] := (productPower.add_right 1).mul (fx.add_right 1)
  have prod : F*((X^q+1)*(X^r+1))=(X^(q*r)+1)*(X+1) := by
    have qodd : q≠2 := by intro h; exact (by decide : (2:ℕ)%429≠19) (by simpa only [h] using hq)
    have rodd : r≠2 := by intro h; exact (by decide : (2:ℕ)%429≠71) (by simpa only [h] using hr)
    have ne : r≠q := by
      intro h
      have eq := congrArg (fun n : ℕ=>n%429) h
      change r%429=q%429 at eq
      rw [hr,hq] at eq
      exact (by decide : (71:ℕ)≠19) eq
    simpa only [F,X,fibre,value,Nat.mul_assoc] using mixed_factor qp rp qodd rodd ne X
  have nonzero : 0<F := by
    by_contra! neg
    rw [show F=0 by omega,zero_mul] at prod
    have positive : 0<(X^(q*r)+1)*(X+1) := by positivity
    omega
  have physical : F*((X^q+1)*(X^r+1)) ≡ num x [MOD p] := by rw [prod]; exact numEq
  have val : F*den x ≡ num x [MOD p] := (denEq.mul_left F).symm.trans physical
  have powpos : 0<2^j := by positivity
  have adj : F-1+2^j=F+(2^j-1) := by omega
  have composite : p∣((F-1)+2^j)*den x := Nat.dvd_of_mod_eq_zero (by
    rw [adj,Nat.add_mul]
    have eq : (F*den x+(2^j-1)*den x)%p=(num x+(2^j-1)*den x)%p := val.add_right _
    exact eq.trans zero)
  have depth := width_le k
  have power : (2:ℕ)^(width s-j)≤2^(27+k-j) := Nat.pow_le_pow_right (by decide) (by change width (idx k)-j≤27+k-j; omega)
  have larger : 2^(width s-j)*257+1≤2^(27+k-j)*257+1 := Nat.add_le_add_right (Nat.mul_le_mul_right 257 power) 1
  exact ⟨j,lt_of_lt_of_le lt depth,p,prime,odd,lt_of_lt_of_le small larger,(prime.dvd_mul.mp composite).resolve_right (fun d=>unit (Nat.mod_eq_zero_of_dvd d))⟩

#print axioms hit
end MixedBlindFinite

namespace MixedBlindFibreBudget
open Finset LargestChildForest BinaryFibreFactorization Polynomial
open private OddFibreResidues.cast_fibre OddFibreResidues.not_power from DivisorFibreLeafCensus
open private PrimePower315Leaves.forest from GlobalPrimePower315

/-- The available dyadic path length grows with the valuation, with no
fixed numerical cutoff in the modulus. -/
theorem dyadic_source (k : ℕ) : ∃s : ℕ,(257:ℕ)^(2^k)=1+2^(8+k)*s := by
  induction k with
  | zero => exact ⟨1,by decide⟩
  | succ k ih =>
    obtain ⟨s,src⟩ := ih
    refine ⟨s+2^(7+k)*s^2,?_⟩
    have e : (2:ℕ)^(8+k)=2*2^(7+k) := by
      rw [show 8+k=7+k+1 by omega,Nat.pow_succ']
    have next : (2:ℕ)^(8+(k+1))=2*2^(8+k) := by
      rw [show 8+(k+1)=(8+k)+1 by omega,Nat.pow_succ']
    rw [Nat.pow_succ 2 k,Nat.pow_mul,pow_two,src,next,e]
    ring

theorem dyadic_fibre {d : ℕ} (odd : Odd d) (big : 1<d) (k : ℕ) :
    2^(8+k)∣fibre (257^(2^k)) d-1 := by
  let b := (257:ℕ)^(2^k)
  let m := (2:ℕ)^(8+k)
  obtain ⟨s,h⟩ := dyadic_source k
  have base : b≡1 [MOD m] := by
    change (257:ℕ)^(2^k)%m=1%m
    rw [h]
    change (1+m*s)%m=1%m
    simp
  have baseCast : (b:ZMod m)=1 := by simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff b 1 m).mpr base
  have F : ((fibre b d:ℕ):ZMod m)=1 := by
    rw [OddFibreResidues.cast_fibre b d m (Nat.one_le_pow (2^k) 257 (by decide)),baseCast,
      eval_one_cyclotomic_not_prime_pow (OddFibreResidues.not_power big odd)]
  have fr : fibre b d ≡ 1 [MOD m] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_one] using F)
  exact fr.symm.dvd'

def pairLabel (d : ℕ) : Prop := ∃q r : ℕ,q.Prime ∧ r.Prime ∧ q%429=19 ∧ r%429=71 ∧ d=q*r
noncomputable def extra (u : ℕ) : Finset ℕ := by
  classical
  exact u.divisors.filter (fun d=>d≠1 ∧ pairLabel d)

theorem combined {a t u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^(19+t)*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^(19+t)*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hu : Odd u) :
    u.divisors.card+1+(MixedSevenUnion.obstructed (19+t) u ∪ extra u).card≤
       (P.filter (fun p=>children P p=∅)).card := by
  classical
  let b := (257:ℕ)^(2^(19+t))
  have info {d} (h : d∈MixedSevenUnion.obstructed (19+t) u ∪ extra u) : d∈u.divisors ∧ d≠1 := by
    rcases mem_union.mp h with l|r
    · exact ⟨(mem_filter.mp l).1,(mem_filter.mp l).2.1⟩
    · exact ⟨(mem_filter.mp r).1,(mem_filter.mp r).2.1⟩
  apply MixedFibreLeafCensus.of_local pr bal seed (by omega) hu (fun _ h=>(info h).1)
    (fun h=>(info h).2 rfl)
  intro d hd T c G
  obtain ⟨mem,ne⟩ := info hd
  have odd := Odd.of_dvd_nat hu (Nat.dvd_of_mem_divisors mem)
  have pos := Nat.pos_of_mem_divisors mem
  have big : 1<d := by omega
  have common := OddFibreResidues.common (by omega : 3≤19+t) big odd
  have bd : (b:ZMod 134217728)=1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Singleton315Values.big_dyadic (by omega))
  have fd : ((fibre b d:ℕ):ZMod 134217728)=1 := by
    rw [OddFibreResidues.cast_fibre b d 134217728 (Nat.one_le_pow (2^(19+t)) 257 (by decide)),bd,
      eval_one_cyclotomic_not_prime_pow (OddFibreResidues.not_power big odd)]
  have fr : fibre b d%134217728=1 := (ZMod.natCast_eq_natCast_iff _ _ _).mp fd
  have dy : 134217728∣fibre b d-1 := by clear * - fr; omega
  rcases mem_union.mp hd with legacy|new
  · exact PrimePower315Leaves.forest G (mem_filter.mp legacy).2.2 common.1 dy
  · obtain ⟨q,r,qp,rp,mq,mr,rfl⟩ := (mem_filter.mp new).2.2
    have full : 2^(27+t)∣fibre b (q*r)-1 := by
      simpa only [show 8+(19+t)=27+t by omega] using dyadic_fibre odd big (19+t)
    exact MixedFiniteFork.two_leaves G (MixedBlindFinite.hit qp rp mq mr t) common.1 full

private theorem neutral11 : ∀v a : Fin 5,MixedCyclotomicSignature.next v
    (MixedCyclotomicSignature.next 1 MixedCyclotomicSignature.start) a=1 := by decide +kernel
private theorem neutral19 : ∀v a : Fin 9,MixedNineteenExact.next 1
    (MixedNineteenExact.next v MixedNineteenExact.start) a=1 := by decide +kernel
private theorem neutral29 : ∀v a : Fin 7,MixedSevenExact.next v
    (MixedSevenExact.next 1 MixedSevenExact.start) a=1 := by decide +kernel

/-- This infinite subfamily escapes the three small moduli simultaneously. -/
theorem invisible {q r : ℕ} (qp : q.Prime) (rp : r.Prime) (hq : q%429=19)
    (hr : r%429=71) (nine : q%9=1) (five : r%5=1) (seven : r%7=1) (t : ℕ) :
    let F := fibre (257^(2^(19+t))) (q*r)
    F%11=1 ∧ F%19=1 ∧ F%29=1 := by
  have qo : q≠2 := by intro eq; rw [eq] at hq; exact (by decide : (2:ℕ)%429≠19) hq
  have ro : r≠2 := by intro eq; rw [eq] at hr; exact (by decide : (2:ℕ)%429≠71) hr
  have neq : q≠r := by intro eq; rw [eq,hr] at hq; exact (by decide : (71:ℕ)≠19) hq
  have f : MixedCyclotomicEleven.Fresh [q,r] (2*(q*r)) := by
    have rfree : ¬r∣2 := fun z=>ro ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp z)
    have qfree : ¬q∣2*r := by
      intro z
      rcases qp.dvd_mul.mp z with a|b
      · exact qo ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp a)
      · exact neq ((Nat.prime_dvd_prime_iff_eq qp rp).mp b)
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
      MixedCyclotomicEleven.Fresh.step (MixedCyclotomicEleven.Fresh.step MixedCyclotomicEleven.Fresh.base rp rfree) qp qfree
  have ch := MixedCyclotomicEleven.source_chain f
  have r5 : MixedCyclotomicTower.i5 r=1 := Fin.ext five
  have q9 : MixedNineteenExact.i9 q=1 := Fin.ext nine
  have r7 : MixedSevenExact.i7 r=1 := Fin.ext seven
  have a := MixedCyclotomicSignature.signature ch (2^(19+t))
  have b := MixedNineteenExact.signature ch (2^(18+t))
  have c := MixedSevenExact.signature ch (2^(19+t))
  simp only [MixedCyclotomicSignature.table,r5,neutral11] at a
  simp only [MixedNineteenExact.table,q9,neutral19] at b
  simp only [MixedSevenExact.table,r7,neutral29] at c
  rw [←Nat.pow_succ',show (18+t).succ=19+t by omega] at b
  exact ⟨congrArg Fin.val a,congrArg Fin.val b,congrArg Fin.val c⟩

private theorem outside_old {k u d : ℕ}
    (flat : let F := fibre (257^(2^k)) d; F%11=1 ∧ F%19=1 ∧ F%29=1) :
    d∉MixedSevenUnion.obstructed k u := by
  intro h
  rcases (Finset.mem_filter.mp h).2.2 with z|z|z
  · exact z flat.1
  · exact z flat.2.1
  · exact z flat.2.2

private theorem member_extra {q r u : ℕ} (qp : q.Prime) (rp : r.Prime)
    (hq : q%429=19) (hr : r%429=71) (dvu : q*r∣u) (nz : u≠0) : q*r∈extra u := by
  classical
  have low : 2*2≤q*r := Nat.mul_le_mul qp.two_le rp.two_le
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvu,nz⟩,by omega,q,r,qp,rp,hq,hr,rfl⟩

private theorem strict_count (S T : Finset ℕ) {d m L : ℕ} (yes : d∈T) (no : d∉S)
    (bound : m+1+(S∪T).card≤L) : m+2+S.card≤L := by
  have sub : insert d S ⊆ S ∪ T := insert_subset (mem_union_right _ yes) subset_union_left
  have lift := card_le_card sub
  rw [card_insert_of_notMem no] at lift
  omega

/-- Every covered pair with its second prime also one modulo seven
gives a strict extra unit over all three existing residue tests. -/
theorem strict_pair {q r a t u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^(19+t)*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^(19+t)*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hu : Odd u) (qp : q.Prime) (rp : r.Prime) (hq : q%429=19) (hr : r%429=71)
    (nine : q%9=1) (five : r%5=1) (seven : r%7=1) (dvd : q*r∣u) :
    u.divisors.card+2+(MixedSevenUnion.obstructed (19+t) u).card≤
      (P.filter (fun p=>children P p=∅)).card := by
  have nz : u≠0 := by obtain ⟨b,h⟩:=hu; omega
  apply strict_count (MixedSevenUnion.obstructed (19+t) u) (extra u) (d:=q*r)
  · exact member_extra qp rp hq hr dvd nz
  · apply outside_old
    exact invisible qp rp hq hr nine five seven t
  · exact combined pr bal seed hu

/-- When 19 and 71 both divide the odd multiplier, the new pair gives a
strict extra unit beyond all the exact 11/19/29 residue tests. -/
theorem strict {a t u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^(19+t)*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^(19+t)*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hu : Odd u) (dvd : 19*71∣u) :
    u.divisors.card+2+(MixedSevenUnion.obstructed (19+t) u).card≤
      (P.filter (fun p=>children P p=∅)).card := by
  exact strict_pair pr bal seed hu (by decide : Nat.Prime 19) (by decide : Nat.Prime 71)
    (by decide) (by decide) (by decide) (by decide) (by decide) dvd

#print axioms dyadic_fibre
#print axioms invisible
#print axioms combined
#print axioms strict
end MixedBlindFibreBudget
