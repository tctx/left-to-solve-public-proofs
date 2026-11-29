import OMAReductions.R_Erdos1052_erdos_1052_R1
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

private theorem odd_prime_in_divisor {a v : ℕ} (large : 2<a) (ad : a∣v)
    (square : ∀ p : ℕ, p.Prime → ¬ p^2∣v) : ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣a := by
  by_cases ha : 2∣a
  · obtain ⟨b,hb⟩ := ha
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd (show b≠1 by omega)
    have away : p≠2 := by
      rintro rfl
      exact square 2 Nat.prime_two ((hb ▸ Nat.mul_dvd_mul_left 2 dv : 2^2∣a).trans ad)
    exact ⟨p,pr,away,hb ▸ dvd_mul_of_dvd_right dv _⟩
  · obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd (show a≠1 by omega)
    exact ⟨p,pr,fun h => ha (h ▸ dv),dv⟩

theorem divisor_order_witness {b m t : ℕ} (hb : 4≤b) (om : Odd m) (dt : t∣m)
    (square : ∀ p : ℕ, p.Prime → ¬ p^2∣b^m+1) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣b^m+1 ∧ orderOf (b : ZMod p) = 2*t := by
  obtain ⟨u,hu⟩ := dt
  have ou : Odd u := (Nat.odd_mul.mp (hu ▸ om)).2
  have ot : Odd t := (Nat.odd_mul.mp (hu ▸ om)).1
  have ht : 0<t := by obtain ⟨j,hj⟩ := ot; omega
  let f := (cyclotomic (2*t) ℤ).eval (b:ℤ)
  have large := sub_one_lt_natAbs_cyclotomic_eval (show 1<2*t by omega) (by omega : b≠1)
  have sub : b^t+1∣b^m+1 := by rw [hu,pow_mul]; simpa using ou.nat_add_dvd_pow_add_pow (b^t) 1
  have fd : f.natAbs∣b^m+1 := (cyclotomic_half_dvd (by omega) ht).trans sub
  obtain ⟨p,pr,p2,pf⟩ := odd_prime_in_divisor (show 2<f.natAbs by dsimp [f]; omega) fd square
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
  exact ⟨p,pr,p2,pd,(isRoot_cyclotomic_iff.mp evalzero).eq_orderOf.symm⟩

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

open OMA.R_Erdos1052_erdos_1052_R1

theorem odd_exponent_divisor_budget {n z k m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (zp : z.Prime) (zo : z≠2) (zd : z∣n)
    (sole : ∀ p : ℕ, p.Prime → p≠2 → p^2∣n → p=z)
    (em : n.factorization z=2^k*m) (om : Odd m)
    (base : 4≤z^(2^k)) (mod4 : z^(n.factorization z)%4=1) :
    m.divisors.card ≤ padicValNat 2 n := by
  classical
  let b := z^(2^k)
  have nn := hn.2.ne'
  have zmem := Nat.mem_primeFactors.mpr ⟨zp,zd,nn⟩
  have ep : n.factorization z≠0 := (zp.factorization_pos_of_dvd nn zd).ne'
  have eq : b^m=z^(n.factorization z) := by dsimp [b]; rw [←pow_mul,em]
  have shift : b^m+1∣2*n := by
    rw [eq,Nat.add_comm,←prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ zmem
  have sq : ∀ p : ℕ, p.Prime → ¬p^2∣b^m+1 := by
    intro p pp dv
    by_cases h : p=2
    · subst p; rw [eq] at dv; omega
    have cop : (p^2).Coprime 2 := (pp.coprime_iff_not_dvd.mpr
      (fun d => h ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d))).pow_left _
    obtain rfl := sole p pp h (cop.dvd_of_dvd_mul_left (dv.trans shift))
    have div := (dvd_pow_self p (by decide : 2≠0)).trans dv
    rw [eq] at div
    exact pp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p ep)).mp div)
  let R := (b^m+1).primeFactors.erase 2
  let P := n.primeFactors.filter (fun p => p≠2)
  have excluded : z∉R := by
    intro hz
    have d := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hz).2
    rw [eq] at d
    exact zp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self z ep)).mp d)
  have u : insert z R ⊆ P := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|hr
    · exact Finset.mem_filter.mpr ⟨zmem,zo⟩
    obtain ⟨p2,mem⟩ := Finset.mem_erase.mp hr
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp mem
    have pn := (pr.dvd_mul.mp (d.trans shift)).resolve_left
      (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h))
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,pn,nn⟩,p2⟩
  have cnt := (Finset.card_le_card u).trans (card_odd_primeFactors_le hn)
  rw [Finset.card_insert_of_notMem excluded] at cnt
  have left : m.divisors.card ≤ R.card := divisor_count_le_odd_root_count base om sq
  omega

#print axioms odd_exponent_divisor_budget
