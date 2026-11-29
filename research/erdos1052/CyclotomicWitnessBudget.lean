import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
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

private theorem odd_prime_outside {a v M : ℕ} (pos : 0<M) (large : 2*M<a) (ad : a∣v)
    (square : ∀ p : ℕ, p.Prime → ¬p^2∣v) : ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣a ∧ ¬p∣M := by
  by_contra! all
  have sf : Squarefree a := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro p pr dv
    exact square p pr ((by simpa only [pow_two] using dv : p^2∣a).trans ad))
  have nonzero : 2*M≠0 := by omega
  have subset : a.primeFactors ⊆ (2*M).primeFactors := by
    intro p hp
    have ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    apply Nat.mem_primeFactors.mpr
    refine ⟨pr,?_,nonzero⟩
    by_cases h : p=2
    · exact h ▸ dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (all p pr h dv) _
  have divides := (Nat.prod_primeFactors_dvd_iff nonzero).mpr subset
  rw [Nat.prod_primeFactors_of_squarefree sf] at divides
  exact (Nat.not_le_of_lt large) (Nat.le_of_dvd (by omega) divides)

theorem divisor_order_outside {b m t M : ℕ} (hb : 4≤b) (om : Odd m) (dt : t∣m)
    (pos : 0<M) (size : 2*M ≤ (b-1)^((2*t).totient))
    (square : ∀ p : ℕ, p.Prime → ¬ p^2∣b^m+1) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣b^m+1 ∧ orderOf (b : ZMod p) = 2*t ∧ ¬p∣M := by
  obtain ⟨u,hu⟩ := dt
  have ou : Odd u := (Nat.odd_mul.mp (hu ▸ om)).2
  have ot : Odd t := (Nat.odd_mul.mp (hu ▸ om)).1
  have ht : 0<t := by obtain ⟨j,hj⟩ := ot; omega
  let f := (cyclotomic (2*t) ℤ).eval (b:ℤ)
  have large := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (show 1<2*t by omega) (by omega : b≠1)
  have sub : b^t+1∣b^m+1 := by rw [hu,pow_mul]; simpa using ou.nat_add_dvd_pow_add_pow (b^t) 1
  have fd : f.natAbs∣b^m+1 := (cyclotomic_half_dvd (by omega) ht).trans sub
  obtain ⟨p,pr,p2,pf,away⟩ := odd_prime_outside pos (size.trans_lt large) fd square
  have pd := pf.trans fd
  have pt : ¬p∣2*t := by
    intro dvd
    rcases pr.dvd_mul.mp dvd with h|h
    · exact p2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
    · exact square p pr (common_prime_lifts pr (pr.odd_of_ne_two p2) (h.trans ⟨u,hu⟩) pd)
  haveI : Fact p.Prime := ⟨pr⟩
  haveI : NeZero ((2*t:ℕ):ZMod p) := ⟨fun h => pt ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  have divInt : (p:ℤ) ∣ f := Int.natAbs_dvd_natAbs.mp (by simpa using pf)
  have evalzero : (cyclotomic (2*t) (ZMod p)).IsRoot (b : ZMod p) := by
    change (cyclotomic (2*t) (ZMod p)).eval (b:ZMod p)=0
    have changeRing := cyclotomic.eval_apply (b:ℤ) (2*t) (Int.castRingHom (ZMod p))
    simpa [f] using changeRing.trans (show (f:ZMod p)=0 from (ZMod.intCast_zmod_eq_zero_iff_dvd f p).mpr divInt)
  exact ⟨p,pr,p2,pd,(isRoot_cyclotomic_iff.mp evalzero).eq_orderOf.symm,away⟩

theorem divisor_order_witness {b m t : ℕ} (hb : 4≤b) (om : Odd m) (dt : t∣m)
    (square : ∀ p : ℕ, p.Prime → ¬ p^2∣b^m+1) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣b^m+1 ∧ orderOf (b : ZMod p) = 2*t := by
  have ht : 0<t := by
    obtain ⟨u,hu⟩ := dt
    obtain ⟨j,hj⟩ := om
    by_contra! no
    have zero : t=0 := by omega
    rw [zero,zero_mul] at hu
    omega
  have exp := (Nat.totient_pos.mpr (by omega : 0<2*t)).ne'
  have size := Nat.le_self_pow exp (b-1)
  obtain ⟨p,hp,h2,hd,ho,_⟩ := divisor_order_outside (M:=1) hb om dt (by decide) (by omega) square
  exact ⟨p,hp,h2,hd,ho⟩

#print axioms divisor_order_witness

theorem divisor_count_le_odd_root_count {b m : ℕ} (hb : 4≤b) (om : Odd m)
    (square : ∀ p : ℕ, p.Prime → ¬ p^2∣b^m+1) :
    m.divisors.card ≤ ((b^m+1).primeFactors.erase 2).card := by
  classical
  let label (p : ℕ) := orderOf (b:ZMod p)/2
  have cover : m.divisors ⊆ ((b^m+1).primeFactors.erase 2).image label := by
    intro t ht
    obtain ⟨p,pr,p2,pd,eq⟩ := divisor_order_witness hb om (Nat.dvd_of_mem_divisors ht) square
    exact Finset.mem_image.mpr ⟨p,Finset.mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr
      ⟨pr,pd,by omega⟩⟩,by dsimp [label]; rw [eq]; omega⟩
  exact (Finset.card_le_card cover).trans Finset.card_image_le

#print axioms divisor_count_le_odd_root_count

#print axioms divisor_order_outside
