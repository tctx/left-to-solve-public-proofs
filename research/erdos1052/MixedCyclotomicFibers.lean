import Mathlib.NumberTheory.Fermat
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
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣b^m+1 ∧ orderOf (b : ZMod p) = 2*t ∧ p∣b^t+1 ∧ ¬p∣M := by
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
  exact ⟨p,pr,p2,pd,(isRoot_cyclotomic_iff.mp evalzero).eq_orderOf.symm,pf.trans (cyclotomic_half_dvd (by omega) ht),away⟩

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

private theorem exactVal {a r : ℕ} (ha : a≠0) (lo : 2^r∣a) (hi : ¬2^(r+1)∣a) : padicValNat 2 a=r := by
  have low := (padicValNat_dvd_iff_le ha).mp lo
  have high : ¬r+1≤padicValNat 2 a := fun h => hi ((padicValNat_dvd_iff_le ha).mpr h)
  omega

theorem pure_shift_order_bound {z s k p c t : ℕ} (hz : 1<z) (hs : s≤k)
    (hodd : ¬2∣z) (vp : padicValNat 2 (z+1)=1) (vm : padicValNat 2 (z-1)=s)
    (pp : p.Prime) (p2 : p≠2) (root : p∣(z^t)^(2^k)+1)
    (shift : p+1=2*z^c) (ev : Even c) : p∣2^(2^(s+1)*t)-1 := by
  have cp : c≠0 := by intro h; rw [h,pow_zero,mul_one] at shift; have := pp.one_lt; omega
  obtain ⟨u,hu⟩ := Nat.pow_pow_add_primeFactors_one_lt pp p2 root
  rw [pow_succ,←Nat.mul_assoc] at hu
  have f : 2^k∣z^c-1 := ⟨u,by rw [Nat.mul_comm]; omega⟩
  have nz : z^c-1≠0 := by have := Nat.one_lt_pow cp hz; omega
  have lower := (padicValNat_dvd_iff_le nz).mp f
  have lte := padicValNat.pow_two_sub_one hz hodd cp ev
  rw [vp,vm] at lte
  have cd : 2^(k-s)∣c := (padicValNat_dvd_iff_le cp).mpr (by omega)
  obtain ⟨j,hj⟩ := cd
  have multiple : c*2^(s+1) = 2^(k+1)*j := by
    rw [hj]; calc
      _ = (2^(k-s)*2^(s+1))*j := by ring
      _ = _ := by rw [←pow_add,show k-s+(s+1)=k+1 by omega]
  have zer := (ZMod.natCast_eq_zero_iff _ _).mpr root
  push_cast at zer
  have neg := eq_neg_of_add_eq_zero_left zer
  have powone : ((z:ZMod p)^t)^(2^(k+1))=1 := by
    rw [pow_succ,pow_mul,neg]; ring
  have big : ((z:ZMod p)^c)^(2^(s+1)*t)=1 := by
    calc
      _ = (((z:ZMod p)^t)^(2^(k+1)))^j := by
        simp only [←pow_mul]
        congr 1
        rw [←Nat.mul_assoc,multiple]
        ring
      _ = _ := by rw [powone,one_pow]
  have eq : (2:ZMod p)*(z:ZMod p)^c=1 := by
    have cast := congrArg (fun n : ℕ => (n:ZMod p)) shift
    push_cast at cast
    simpa using cast.symm
  have both := congrArg (fun x : ZMod p => x^(2^(s+1)*t)) eq
  simp only [mul_pow,big,mul_one,one_pow] at both
  apply (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact both.symm


theorem mixed_fiber_witness {z s k m t : ℕ} (hz : z=17 ∧ s=4 ∨ z=257 ∧ s=8)
    (hk : 8≤k) (om : Odd m) (dt : t∣m) (density : t≤2*(2*t).totient)
    (square : ∀ p : ℕ, p.Prime → ¬p^2∣(z^(2^k))^m+1)
    (res : ∀ p : ℕ, p.Prime → p≠2 → p∣(z^(2^k))^m+1 → p%3=1) :
    ∃ p r : ℕ, p.Prime ∧ p≠2 ∧ p∣(z^(2^k))^m+1 ∧ orderOf ((z^(2^k):ℕ):ZMod p)=2*t
      ∧ r.Prime ∧ r≠2 ∧ r≠z ∧ r∣p+1 := by
  have tp : 0<t := by
    obtain ⟨j,hj⟩ := dt
    obtain ⟨v,hv⟩ := om
    by_contra! no; have zero : t=0 := by omega
    rw [zero,zero_mul] at hj; omega
  have base : 2^s<z := by rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have zs : 4≤z := by rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have bbig := Nat.le_self_pow (Nat.two_pow_pos k).ne' z
  let E := 2^(s+1)*t
  let M := 2^E-1
  have ep : 0<E := Nat.mul_pos (Nat.two_pow_pos _) tp
  have nz := Nat.one_lt_pow ep.ne' (by decide : 1<2)
  have pos : 0<M := by dsimp [M]; omega
  have bpow := Nat.pow_lt_pow_left base (Nat.two_pow_pos k).ne'
  rw [←pow_mul] at bpow
  have coeff : 2*2^(s+1)+1 ≤ s*2^k := by
    have lower := Nat.pow_le_pow_right (by decide : 0<2) hk
    rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at lower ⊢ <;> omega
  let f := (2*t).totient
  have fp : 0<f := Nat.totient_pos.mpr (by omega)
  have eBound : E+1≤(s*2^k)*f := by
    have h1 := Nat.mul_le_mul_left (2^(s+1)) density
    change t≤2*f at density
    change 2^(s+1)*t≤2^(s+1)*(2*f) at h1
    have h2 := Nat.mul_le_mul_right f coeff
    dsimp [E]
    nlinarith only [h1,h2,fp]
  have hsize : 2*M ≤ (z^2^k-1)^f := by
    calc
      2*M ≤ 2^(E+1) := by dsimp [M]; rw [pow_succ]; omega
      _ ≤ 2^((s*2^k)*f) := Nat.pow_le_pow_right (by decide) eBound
      _ ≤ (z^2^k-1)^f := by rw [pow_mul]; exact Nat.pow_le_pow_left (by omega) _
  obtain ⟨p,pp,p2,pd,ord,pt,away⟩ := divisor_order_outside (by omega : 4≤z^2^k) om dt pos hsize square
  have root : p∣(z^t)^(2^k)+1 := by simpa only [←pow_mul,Nat.mul_comm t] using pt
  have mod3 := res p pp p2 pd
  have imp (c : ℕ) : p+1≠2*z^c := by
    intro shift
    have ev : Even c := by
      by_contra no
      obtain ⟨j,hj⟩ := Nat.not_even_iff_odd.mp no
      have zz : z^2 ≡ 1 [MOD 3] := by rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
      have val : z^c ≡ 2 [MOD 3] := by
        rw [hj,pow_succ,pow_mul]
        simpa using (zz.pow j).mul (show z ≡ 2 [MOD 3] by rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
      change z^c%3=2 at val; omega
    apply away
    rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      exact pure_shift_order_bound (by decide) (by omega) (by decide)
        (exactVal (by decide) (by decide) (by decide)) (exactVal (by decide) (by decide) (by decide)) pp p2 root shift ev
  obtain ⟨u,hu⟩ := Nat.pow_pow_add_primeFactors_one_lt pp p2 root
  rw [show k+1=(k-1)+2 by omega,pow_add,←Nat.mul_assoc] at hu
  let a := u*2^(k-1)
  have hs : p+1=2*(2*a+1) := by dsimp [a]; omega
  suffices ex : ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r≠z ∧ r∣p+1 by
    obtain ⟨r,rr⟩ := ex
    exact ⟨p,r,pp,p2,pd,ord,rr⟩
  by_contra! no
  have pure := Nat.eq_prime_pow_of_unique_prime_dvd (n:=2*a+1) (p:=z) (by omega) (by
    intro r pr rd
    by_contra rz
    have odd : r≠2 := by intro h; rw [h] at rd; omega
    exact no r pr odd rz (hs ▸ dvd_mul_of_dvd_right rd 2))
  exact imp _ (hs.trans (congrArg (2*·) pure))

#print axioms mixed_fiber_witness
