import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic
import Mathlib.Tactic.NormNum.Prime

-- A common odd prime of the exponent and the shifted power occurs at least twice.
theorem common_prime_lifts {q b e : ℕ} (hq : q.Prime) (odd : Odd q)
    (he : q ∣ e) (h : q ∣ b^e+1) : q^2 ∣ b^e+1 := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨t,rfl⟩ := he
  rw [Nat.mul_comm q t, pow_mul] at h ⊢
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  rw [ZMod.pow_card] at hz
  have base : q ∣ b^t+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hz)
  have away : ¬ q ∣ b^t := by
    intro bad
    have one : q ∣ 1 := (Nat.dvd_add_right bad).mp base
    exact hq.not_dvd_one one
  have v := padicValNat.pow_add_pow odd base away odd
  simp only [one_pow, padicValNat_self] at v
  have k : 1 ≤ padicValNat q (b^t+1) := (padicValNat_dvd_iff_le (by omega : b^t+1 ≠ 0)).mp
    (by simpa using base : q^1 ∣ b^t+1)
  apply (padicValNat_dvd_iff_le (by omega : (b^t)^q+1 ≠ 0)).mpr
  omega


open Polynomial

private theorem cyclotomic_half_dvd {b t : ℕ} (hb : 1<b) (ht : 0<t) :
    ((cyclotomic (2*t) ℤ).eval (b:ℤ)).natAbs ∣ b^t+1 := by
  have hd : t∈(2*t).properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,by omega⟩
  obtain ⟨f,hf⟩ := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hd
  have coef := congrArg (Polynomial.eval (b:ℤ)) hf
  simp only [eval_sub,eval_mul,eval_pow,eval_X,eval_one] at coef
  have nz : (b:ℤ)^t-1≠0 := by
    have bb := Nat.one_lt_pow ht.ne' hb
    apply sub_ne_zero.mpr
    exact_mod_cast (by omega : b^t ≠ 1)
  have prod : ((b:ℤ)^t-1)*((b:ℤ)^t+1)=((b:ℤ)^t-1)*((cyclotomic (2*t) ℤ).eval (b:ℤ)*f.eval (b:ℤ)) := by
    rw [←mul_assoc,←coef,two_mul,pow_add]; ring
  have d : (cyclotomic (2*t) ℤ).eval (b:ℤ) ∣ (b:ℤ)^t+1 :=
    ⟨_,mul_left_cancel₀ nz prod⟩
  rw [show (b:ℤ)^t+1 = ((b^t+1:ℕ):ℤ) by push_cast; rfl] at d
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr d


namespace BinaryMixedDescent

theorem prime_not_one {M w : ℕ} (pos : 0<w) (bad : ¬w≡1 [MOD M]) :
    ∃ p : ℕ,p.Prime ∧ p∣w ∧ ¬p≡1 [MOD M] := by
  induction w using induction_on_primes with
  | zero => omega
  | one => exact (bad .rfl).elim
  | prime_mul p a pp ih =>
    by_cases pr : p≡1 [MOD M]
    · have ap : 0<a := Nat.pos_of_ne_zero (fun h => by simp [h] at pos)
      have ab : ¬a≡1 [MOD M] := fun h => bad (by simpa using pr.mul h)
      obtain ⟨r,rp,rd,rb⟩ := ih ap ab
      exact ⟨r,rp,dvd_mul_of_dvd_right rd _,rb⟩
    · exact ⟨p,pp,dvd_mul_right _ _,pr⟩

/-- An odd half-shift with a detectable residue defect has an odd ordinary child.
This works at all dyadic levels through 256, so it can be iterated. -/
theorem smaller_residue {p L : ℕ} (four : p≡1 [MOD 4])
    (z : 257≡1 [MOD L]) (bad : ¬p≡1 [MOD 2*L]) :
    ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r≠257 ∧ r∣p+1 ∧ ¬r≡1 [MOD L] := by
  have odd : p%2=1 := (Nat.mod_mod_of_dvd p (by decide : 2∣4)).symm.trans
    (by change p%4%2=1; rw [show p%4=1 from four])
  let w := (p+1)/2
  have pair : 2*w=p+1 := by dsimp [w]; omega
  have pos : 0<w := by omega
  have badw : ¬w≡1 [MOD L] := by
    intro hw
    apply bad
    apply Nat.ModEq.add_right_cancel' 1
    have scaled := hw.mul_left' 2
    simpa only [pair,Nat.mul_one] using scaled
  obtain ⟨r,rp,dv,rb⟩ := prime_not_one pos badw
  have r2 : r≠2 := by
    rintro rfl
    obtain ⟨u,hu⟩ := dv
    have h4 : p%4=1 := four
    omega
  exact ⟨r,rp,r2,fun h => rb (h ▸ z),pair ▸ dvd_mul_of_dvd_right dv 2,rb⟩

theorem root_from_fiber {w : ℕ} (pos : 0<w) (res : w≡257 [MOD 512])
    (root : ∀ p : ℕ,p.Prime → p∣w → p≡1 [MOD 4]) :
    ∃ p r : ℕ, p.Prime ∧ p∣w ∧ ¬p≡1 [MOD 512] ∧
      r.Prime ∧ r≠2 ∧ r≠257 ∧ r∣p+1 ∧ ¬r≡1 [MOD 256] := by
  have bad : ¬w≡1 [MOD 512] := fun h => (by decide : ¬257≡1 [MOD 512]) (res.symm.trans h)
  obtain ⟨p,pp,pw,pb⟩ := prime_not_one pos bad
  have ord := root p pp pw
  obtain ⟨r,rp,r2,rz,rd,rb⟩ := smaller_residue ord (by decide : 257≡1 [MOD 256]) pb
  exact ⟨p,r,pp,pw,pb,rp,r2,rz,rd,rb⟩


private theorem one_of_odd_not_three {p : ℕ} (odd : p%2=1) (no : p%4≠3) :
    p≡1 [MOD 4] := by
  have a := (Nat.mod_mod_of_dvd p (by decide : 2∣4)).trans odd
  have b := Nat.mod_lt p (by decide : 0<4)
  change p%4=1
  omega

theorem root_four {p m : ℕ} (pos : 0<m) (pp : p.Prime) (div : p∣256^m+1) :
    p≡1 [MOD 4] := by
  letI : Fact p.Prime := ⟨pp⟩
  have even : 2∣256^m := (by decide : 2∣256).trans (dvd_pow_self _ pos.ne')
  have p2 : p≠2 := fun eq => (by decide : ¬2∣1)
    ((Nat.dvd_add_right even).mp (eq ▸ div))
  apply one_of_odd_not_three (Nat.odd_iff.mp (pp.odd_of_ne_two p2))
  apply ZMod.exists_sq_eq_neg_one_iff.mp
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at hz
  have sq : ((16:ZMod p)^m)^2=(256:ZMod p)^m := by
    rw [←pow_mul,Nat.mul_comm m 2,pow_mul]
    norm_num
  refine ⟨(16:ZMod p)^m,?_⟩
  calc
    (-1:ZMod p) = 256^m := by linear_combination -hz
    _ = _ := by rw [←sq,pow_two]

end BinaryMixedDescent

namespace BinaryCyclotomicResidue
open Polynomial

/-- Adjoining an odd prime missing from the cyclotomic index preserves the
value at a square-zero element when its successor is its own inverse. -/
theorem squarefree_eval {R : Type*} [CommRing R] (x : R)
    (nilpotent : x^2=0) (involution : (x+1)*(x+1)=1)
    (t : ℕ) (odd : Odd t) (sf : Squarefree t) :
    (cyclotomic (2*t) R).eval x=x+1 := by
  induction t using induction_on_primes with
  | zero => simp at odd
  | one => simp [cyclotomic_two]
  | prime_mul p t hp ih =>
    obtain ⟨op,ot⟩ := Nat.odd_mul.mp odd
    have cop := Nat.coprime_of_squarefree_mul sf
    have no : ¬p∣2*t := by
      intro dv
      rcases hp.dvd_mul.mp dv with d|d
      · have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d
        subst p
        exact (by decide : (2:ℕ)%2 ≠ 1) (Nat.odd_iff.mp op)
      · exact hp.coprime_iff_not_dvd.mp cop d
    have tp : 0<t := by obtain ⟨r,hr⟩ := ot; omega
    have vanish : x^p=0 := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hp.two_le
      rw [hk,pow_add,nilpotent,zero_mul]
    have prev := ih ot sf.of_mul_right
    have mul := congrArg (Polynomial.eval x) (cyclotomic_expand_eq_cyclotomic_mul hp no R)
    rw [expand_eval,vanish,←coeff_zero_eq_eval_zero,cyclotomic_coeff_zero R (by omega),
      eval_mul,prev] at mul
    rw [show 2*(p*t)=2*t*p by ring]
    calc
      _ = ((cyclotomic (2*t*p) R).eval x)*((x+1)*(x+1)) := by rw [involution,mul_one]
      _ = _ := by rw [←mul_assoc,←mul,one_mul]

/-- The exact residue of the positive integer cyclotomic factor in 256^m+1. -/
theorem phi256_mod512 {t : ℕ} (odd : Odd t) (sf : Squarefree t) :
    ((cyclotomic (2*t) ℤ).eval 256).natAbs ≡ 257 [MOD 512] := by
  have val := squarefree_eval (R:=ZMod 512) 256 (by decide) (by decide) t odd sf
  have mapped := cyclotomic.eval_apply (256:ℤ) (2*t) (Int.castRingHom (ZMod 512))
  change (cyclotomic (2*t) (ZMod 512)).eval 256 =
    (((cyclotomic (2*t) ℤ).eval 256 : ℤ) : ZMod 512) at mapped
  have nn : 0≤(cyclotomic (2*t) ℤ).eval 256 := by
    by_cases ht : t=1
    · simp [ht,cyclotomic_two]
    · obtain ⟨u,hu⟩ := odd
      exact (cyclotomic_pos (by omega : 2<2*t) (256:ℤ)).le
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [← Int.cast_natCast,Int.natAbs_of_nonneg nn,←mapped,val]
  decide

end BinaryCyclotomicResidue

open Polynomial
private theorem binarySquareMod : (256:ZMod 257)^2=1 := by decide

theorem squarefree_mixed_order {m t : ℕ} (om : Odd m) (dt : t∣m)
    (sf : Squarefree t) (big : 1<t)
    (square : ∀ p : ℕ, p.Prime → ¬p^2 ∣ 256^m+1) :
    ∃ p r : ℕ, p.Prime ∧ p≠257 ∧ p∣256^m+1 ∧ orderOf (256:ZMod p)=2*t ∧
      ¬p≡1 [MOD 512] ∧ r.Prime ∧ r≠2 ∧ r≠257 ∧ r∣p+1 ∧ ¬r≡1 [MOD 256] := by
  obtain ⟨u,hu⟩ := dt
  have ou := (Nat.odd_mul.mp (hu ▸ om)).2
  have ot := (Nat.odd_mul.mp (hu ▸ om)).1
  have ht : 0<t := by omega
  let f := (cyclotomic (2*t) ℤ).eval (256:ℤ)
  have sub : 256^t+1∣256^m+1 := by rw [hu,pow_mul]; simpa using ou.nat_add_dvd_pow_add_pow (256^t) 1
  have fd : f.natAbs∣256^m+1 := (cyclotomic_half_dvd (by decide : 1<256) ht).trans sub
  have res := BinaryCyclotomicResidue.phi256_mod512 ot sf
  have non : 0<f.natAbs := by
    by_contra! no
    have zero : f.natAbs=0 := by omega
    change f.natAbs≡257 [MOD 512] at res
    rw [zero] at res
    exact (by decide : ¬0≡257 [MOD 512]) res
  have mpos : 0<m := by obtain ⟨b,hb⟩ := om; omega
  obtain ⟨p,r,pr,pf,pb,rp,r2,rz,rd,rb⟩ := BinaryMixedDescent.root_from_fiber non res
    (fun p pp pd => BinaryMixedDescent.root_four mpos pp (pd.trans fd))
  have pd := pf.trans fd
  have four := BinaryMixedDescent.root_four mpos pr pd
  have p2 : p≠2 := fun e => (by decide : ¬2≡1 [MOD 4]) (e ▸ four)
  have pt : ¬p∣2*t := by
    intro dvd
    rcases pr.dvd_mul.mp dvd with h|h
    · exact p2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
    · exact square p pr (common_prime_lifts pr (pr.odd_of_ne_two p2) (h.trans ⟨u,hu⟩) pd)
  haveI : Fact p.Prime := ⟨pr⟩
  haveI : NeZero ((2*t:ℕ):ZMod p) := ⟨fun h => pt ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  have divInt : (p:ℤ) ∣ f := Int.natAbs_dvd_natAbs.mp (by simpa using pf)
  have evalzero : (cyclotomic (2*t) (ZMod p)).IsRoot (256 : ZMod p) := by
    change (cyclotomic (2*t) (ZMod p)).eval (256:ZMod p)=0
    have changeRing := cyclotomic.eval_apply (256:ℤ) (2*t) (Int.castRingHom (ZMod p))
    simpa [f] using changeRing.trans (show (f:ZMod p)=0 from (ZMod.intCast_zmod_eq_zero_iff_dvd f p).mpr divInt)

  have ord := (isRoot_cyclotomic_iff.mp evalzero).eq_orderOf.symm
  have pz : p≠257 := by
    intro e
    subst p
    have dvd := orderOf_dvd_of_pow_eq_one binarySquareMod
    rw [ord] at dvd
    have := Nat.le_of_dvd (by decide : 0<2) dvd
    omega
  exact ⟨p,r,pr,pz,pd,ord,pb,rp,r2,rz,rd,rb⟩
#print axioms squarefree_mixed_order

namespace BinaryMixedDescent
/-- A directed path of ordinary shift factors, indexed by its exact length. -/
inductive OrdinaryPath : ℕ → ℕ → ℕ → Prop
  | nil (p) : OrdinaryPath 0 p p
  | step {p r q n} : r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p+1 →
      OrdinaryPath n r q → OrdinaryPath (n+1) p q

/-- A dyadic residue defect forces a prime congruent to 3 modulo 4 within
k shifts. The bound on k ensures that 257 cannot absorb the defect. -/
theorem wide_within {k p : ℕ} (hk : k ≤ 7) (pp : p.Prime) (p2 : p ≠ 2)
    (bad : ¬p≡1 [MOD 2^(k+2)]) :
    ∃ q n : ℕ, q.Prime ∧ q%4=3 ∧ n ≤ k ∧ OrdinaryPath n p q := by
  induction k generalizing p with
  | zero =>
    have ob := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
    change ¬p%4=1 at bad
    exact ⟨p,0,pp,by omega,by omega,.nil p⟩
  | succ k ih =>
    by_cases four : p≡1 [MOD 4]
    · have div : 2^(k+2) ∣ 2^8 := Nat.pow_dvd_pow _ (by omega)
      have z : 257≡1 [MOD 2^(k+2)] :=
        Nat.ModEq.of_dvd div (show 257≡1 [MOD 2^8] by decide)
      have next : ¬p≡1 [MOD 2*2^(k+2)] := by
        have ex : 2^(k+1+2) = 2*2^(k+2) := by rw [show k+1+2=k+2+1 by omega, pow_succ']
        exact ex ▸ bad
      obtain ⟨r,rp,r2,rz,rd,rb⟩ := smaller_residue four z next
      obtain ⟨q,n,qp,qwide,nd,path⟩ := ih (by omega) rp r2 rb
      exact ⟨q,n+1,qp,qwide,by omega,.step rp r2 rz rd path⟩
    · have ob := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
      change ¬p%4=1 at four
      exact ⟨p,0,pp,by omega,by omega,.nil p⟩

theorem path_mem {U : Finset ℕ} {n p q : ℕ} (hp : p∈U)
    (closure : ∀ p∈U, ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p+1 → r∈U)
    (path : OrdinaryPath n p q) : q∈U := by
  induction path with
  | nil => exact hp
  | step rp r2 rz rd _ ih => exact ih (closure _ hp _ rp r2 rz rd)

#print axioms wide_within
#print axioms path_mem
end BinaryMixedDescent

theorem squarefree_wide_witness {m t : ℕ} (om : Odd m) (dt : t∣m)
    (sf : Squarefree t) (big : 1<t)
    (square : ∀ p : ℕ, p.Prime → ¬p^2 ∣ 256^m+1) :
    ∃ p q n : ℕ, p.Prime ∧ p≠257 ∧ p∣256^m+1 ∧ orderOf (256:ZMod p)=2*t ∧
      q.Prime ∧ q%4=3 ∧ n≤7 ∧ BinaryMixedDescent.OrdinaryPath n p q := by
  obtain ⟨p,_,pp,pz,pd,ord,bad,_⟩ := squarefree_mixed_order om dt sf big square
  have p2 : p≠2 := by
    intro eq
    subst p
    have mpos : 0<m := by obtain ⟨k,hk⟩ := om; omega
    have even : 2 ∣ 256^m := dvd_pow (by decide) mpos.ne'
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right even).mp pd)
  obtain ⟨q,n,qp,qw,nb,path⟩ := BinaryMixedDescent.wide_within (k:=7) (by decide) pp p2 bad
  exact ⟨p,q,n,pp,pz,pd,ord,qp,qw,nb,path⟩
#print axioms squarefree_wide_witness



/- Distinct seed primes cannot consume the same ordinary descendant when every
ordinary child has a unique source. Edges point from a prime to a shift factor. -/
namespace BinaryTraceDisjoint

inductive Trace {α : Type*} (edge : α → α → Prop) (r : α) : α → Prop
  | root : Trace edge r r
  | next {p q} : Trace edge r p → edge p q → Trace edge r q

theorem unique_root {α : Type*} {edge : α → α → Prop} {r s q : α}
    (unique : ∀ {p p' q}, edge p q → edge p' q → p=p')
    (start : ∀ p, ¬edge p r) (start' : ∀ p, ¬edge p s)
    (one : Trace edge r q) (two : Trace edge s q) : r=s := by
  induction one with
  | root =>
    cases two with
    | root => rfl
    | next _ edge => exact (start _ edge).elim
  | next path last ih =>
    cases two with
    | root => exact (start' _ last).elim
    | next prev final =>
      have eq := unique last final
      cases eq
      exact ih prev

/-- A distinct root for each index, and a wide descendant for each root,
give a lower bound on the size of the finite set of wide primes. -/
theorem count_le {α ι : Type*} [DecidableEq ι] (I : Finset ι) (W : Finset α)
    (root : ι → α) (edge : α → α → Prop)
    (unique : ∀ {p p' q}, edge p q → edge p' q → p=p')
    (fresh : ∀ i∈I, ∀ p, ¬edge p (root i))
    (distinct : Set.InjOn root (↑I : Set ι))
    (reach : ∀ i∈I, ∃ q∈W, Trace edge (root i) q) : I.card ≤ W.card := by
  classical
  let f (i : I) : W := ⟨Classical.choose (reach i i.property),
    (Classical.choose_spec (reach i i.property)).1⟩
  have hit (i : I) : Trace edge (root i) (f i).val :=
    (Classical.choose_spec (reach i i.property)).2
  apply Finset.card_le_card_of_injective (f:=f)
  intro i j eq
  have endpoints := congrArg Subtype.val eq
  have roots := @unique_root α edge (root i) (root j) (f i).val (fun a b => unique a b) (fresh i i.property) (fresh j j.property)
    (hit i) (endpoints.symm ▸ hit j)
  exact Subtype.ext (distinct i.property j.property roots)

#print axioms unique_root
#print axioms count_le
end BinaryTraceDisjoint

/-- Under the unique-supply conditions of the binary component, each
nontrivial squarefree divisor of m consumes a distinct wide prime. -/
theorem squarefree_divisor_wide_count {m : ℕ} (om : Odd m)
    (U : Finset ℕ) (square : ∀ p : ℕ, p.Prime → ¬p^2 ∣ 256^m+1)
    (seed : ∀ p : ℕ, p.Prime → p≠257 → p∣256^m+1 → p∈U)
    (closed : ∀ p∈U, ∀ r : ℕ, r.Prime → r≠2 → r≠257 → r∣p+1 → r∈U)
    (unique : ∀ p∈U, ∀ s∈U, ∀ q∈U, q∣p+1 → q∣s+1 → p=s)
    (fresh : ∀ p∈U, ∀ r∈U, r∣256^m+1 → ¬r∣p+1) :
    (m.divisors.filter (fun t => Squarefree t ∧ 1<t)).card ≤
      (U.filter (fun q => q%4=3)).card := by
  classical
  let I := m.divisors.filter (fun t => Squarefree t ∧ 1<t)
  let W := U.filter (fun q => q%4=3)
  let edge (p q : ℕ) := p∈U ∧ q∈U ∧ q∣p+1
  have tracked {p q n r : ℕ} (path : BinaryMixedDescent.OrdinaryPath n p q)
      (pu : p∈U) (reached : BinaryTraceDisjoint.Trace edge r p) :
      q∈U ∧ BinaryTraceDisjoint.Trace edge r q := by
    induction path with
    | nil => exact ⟨pu,reached⟩
    | step rp r2 rz rd _ ih =>
      have child := closed _ pu _ rp r2 rz rd
      exact ih child (.next reached ⟨pu,child,rd⟩)
  have pick (i : I) : ∃ p q : ℕ, p∈U ∧ p∣256^m+1 ∧ orderOf (256:ZMod p)=2*i.val ∧
      q∈W ∧ BinaryTraceDisjoint.Trace edge p q := by
    obtain ⟨it,sf,big⟩ := Finset.mem_filter.mp i.property
    obtain ⟨p,q,n,pp,pz,pd,ord,_,qw,_,path⟩ :=
      squarefree_wide_witness om (Nat.dvd_of_mem_divisors it) sf big square
    have pu := seed p pp pz pd
    obtain ⟨qu,trace⟩ := tracked path pu (.root)
    exact ⟨p,q,pu,pd,ord,Finset.mem_filter.mpr ⟨qu,qw⟩,trace⟩
  choose p q pu pd ord qw trace using pick
  let f (i : I) : W := ⟨q i,qw i⟩
  apply Finset.card_le_card_of_injective (f:=f)
  intro i j eq
  have e : q i=q j := congrArg Subtype.val eq
  have uniq {a b c : ℕ} (ac : edge a c) (bc : edge b c) := unique a ac.1 b bc.1 c ac.2.1 ac.2.2 bc.2.2
  have source (i : I) (a : ℕ) : ¬edge a (p i) :=
    fun ed => fresh _ ed.1 _ (pu i) (pd i) ed.2.2
  have roots := @BinaryTraceDisjoint.unique_root ℕ edge (p i) (p j) (q i) (fun ac bc => uniq ac bc)
    (source i) (source j) (trace i) (e.symm ▸ trace j)
  have oj := ord j
  rw [←roots,ord i] at oj
  exact Subtype.ext (by omega)
#print axioms squarefree_divisor_wide_count
