import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

set_option maxRecDepth 4000

private theorem exactVal {a r : ℕ} (ha : a≠0) (lo : 2^r∣a) (hi : ¬2^(r+1)∣a) : padicValNat 2 a=r := by
  have low := (padicValNat_dvd_iff_le ha).mp lo
  have high : ¬r+1≤padicValNat 2 a := fun h => hi ((padicValNat_dvd_iff_le ha).mpr h)
  omega

theorem pure_shift_order_data {z s k p c t : ℕ} (hz : 1<z) (hs : s≤k)
    (hodd : ¬2∣z) (vp : padicValNat 2 (z+1)=1) (vm : padicValNat 2 (z-1)=s)
    (pp : p.Prime) (p2 : p≠2) (root : p∣(z^t)^(2^k)+1)
    (shift : p+1=2*z^c) (ev : Even c) : p∣2^(2^(s+1)*t)-1 ∧ 2^(k-s)∣c := by
  have cp : c≠0 := by intro h; rw [h,pow_zero,mul_one] at shift; have := pp.one_lt; omega
  obtain ⟨u,hu⟩ := Nat.pow_pow_add_primeFactors_one_lt pp p2 root
  rw [pow_succ,←Nat.mul_assoc] at hu
  have f : 2^k∣z^c-1 := ⟨u,by rw [Nat.mul_comm]; omega⟩
  have nz : z^c-1≠0 := by have := Nat.one_lt_pow cp hz; omega
  have lower := (padicValNat_dvd_iff_le nz).mp f
  have lte := padicValNat.pow_two_sub_one hz hodd cp ev
  rw [vp,vm] at lte
  have cd : 2^(k-s)∣c := (padicValNat_dvd_iff_le cp).mpr (by omega)
  refine ⟨?_,cd⟩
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

theorem pure_shift_order_bound {z s k p c t : ℕ} (hz : 1<z) (hs : s≤k)
    (hodd : ¬2∣z) (vp : padicValNat 2 (z+1)=1) (vm : padicValNat 2 (z-1)=s)
    (pp : p.Prime) (p2 : p≠2) (root : p∣(z^t)^(2^k)+1)
    (shift : p+1=2*z^c) (ev : Even c) : p∣2^(2^(s+1)*t)-1 :=
  (pure_shift_order_data hz hs hodd vp vm pp p2 root shift ev).1

theorem pure_shift_cost {z s k p c t : ℕ} (hz : 1<z) (base : 2^s<z) (hs : s≤k)
    (hodd : ¬2∣z) (vp : padicValNat 2 (z+1)=1) (vm : padicValNat 2 (z-1)=s)
    (pp : p.Prime) (p2 : p≠2) (root : p∣(z^t)^(2^k)+1)
    (shift : p+1=2*z^c) (ev : Even c) : s*2^(k-s)<2^(s+1)*t := by
  obtain ⟨bound,cd⟩ := pure_shift_order_data hz hs hodd vp vm pp p2 root shift ev
  have cp : 0<c := by
    by_contra! no
    have h : c=0 := by omega
    rw [h,pow_zero,mul_one] at shift
    have := pp.one_lt
    omega
  have tp : t≠0 := by
    intro h
    rw [h,pow_zero,one_pow] at root
    exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (by simpa using root))
  have pos : 0<2^(s+1)*t := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pos_of_ne_zero tp)
  have large := Nat.one_lt_pow (Nat.ne_of_gt pos) (by decide : 1<2)
  have cap := Nat.le_of_dvd (show 0<2^(2^(s+1)*t)-1 by omega) bound
  have left := Nat.mul_le_mul_left s (Nat.le_of_dvd cp cd)
  have high : 2^(s*c)<2^(2^(s+1)*t) := by
    rw [pow_mul]
    have lt := Nat.pow_lt_pow_left base cp.ne'
    omega
  have e := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp high
  omega

private theorem pure_shift_bound {z s k p c : ℕ} (hz : 1<z) (hs : s≤k)
    (hodd : ¬2∣z) (vp : padicValNat 2 (z+1)=1) (vm : padicValNat 2 (z-1)=s)
    (pp : p.Prime) (p2 : p≠2) (root : p∣z^(2^k)+1)
    (shift : p+1=2*z^c) (ev : Even c) : p∣2^(2^(s+1))-1 := by
  simpa only [Nat.mul_one] using (pure_shift_order_bound (t:=1) hz hs hodd vp vm pp p2 (by simpa using root) shift ev)

theorem no_pure_fermat_root {z k p c : ℕ} (hz : z=17 ∨ z=257) (hk : 8≤k)
    (pp : p.Prime) (p2 : p≠2) (res : p%3=1) (root : p∣z^(2^k)+1) :
    p+1≠2*z^c := by
  intro shift
  have ev : Even c := by
    by_contra no
    obtain ⟨j,hj⟩ := Nat.not_even_iff_odd.mp no
    have zz : z^2 ≡ 1 [MOD 3] := by rcases hz with rfl|rfl <;> decide
    have val : z^c ≡ 2 [MOD 3] := by
      rw [hj,pow_succ,pow_mul]
      simpa using (zz.pow j).mul (show z ≡ 2 [MOD 3] by rcases hz with rfl|rfl <;> decide)
    change z^c%3=2 at val
    omega
  have cp : 0<c := by
    by_contra! hc
    have eq : c=0 := by omega
    rw [eq,pow_zero,mul_one] at shift
    have := pp.one_lt
    omega
  rcases hz with rfl|rfl
  · have h := pure_shift_bound (s:=4) (by decide) (by omega) (by decide) (exactVal (by decide) (by decide) (by decide)) (exactVal (by decide) (by decide) (by decide)) pp p2 root shift ev
    have cap := Nat.le_of_dvd (by decide) h
    have csmall : c<8 := by
      by_contra! hc
      have := Nat.pow_le_pow_right (by decide : 0<17) hc
      norm_num at cap this; omega
    have tab : ∀ j : Fin 8, 0<j.val → ¬(2*17^j.val-1)∣2^(2^(4+1))-1 := by decide +kernel
    exact tab ⟨c,csmall⟩ cp (by simpa only [←shift,Nat.add_sub_cancel] using h)
  · have h := pure_shift_bound (s:=8) (by decide) hk (by decide) (exactVal (by decide) (by decide) (by decide)) (exactVal (by decide) (by decide) (by decide)) pp p2 root shift ev
    have cap := Nat.le_of_dvd (by decide) h
    have csmall : c<64 := by
      by_contra! hc
      have := Nat.pow_le_pow_right (by decide : 0<257) hc
      norm_num at cap this; omega
    have tab : ∀ j : Fin 64, 0<j.val → ¬(2*257^j.val-1)∣2^(2^(8+1))-1 := by decide +kernel
    exact tab ⟨c,csmall⟩ cp (by simpa only [←shift,Nat.add_sub_cancel] using h)

#print axioms no_pure_fermat_root

theorem fermat_root_has_mixed_shift {z k p : ℕ} (hz : z=17 ∨ z=257) (hk : 8≤k)
    (pp : p.Prime) (p2 : p≠2) (res : p%3=1) (root : p∣z^(2^k)+1) :
    ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r≠z ∧ r∣p+1 := by
  obtain ⟨u,hu⟩ := Nat.pow_pow_add_primeFactors_one_lt pp p2 root
  rw [show k+1=(k-1)+2 by omega,pow_add,←Nat.mul_assoc] at hu
  let a := u*2^(k-1)
  have hs : p+1=2*(2*a+1) := by change p+1=2*(2*(u*2^(k-1))+1); omega
  by_contra! no
  have pure := Nat.eq_prime_pow_of_unique_prime_dvd (n:=2*a+1) (p:=z) (by omega) (by
    intro r pr rd
    by_contra rz
    have odd : r≠2 := by intro h; rw [h] at rd; omega
    exact no r pr odd rz (hs ▸ dvd_mul_of_dvd_right rd 2))
  exact no_pure_fermat_root hz hk pp p2 res root (hs.trans (congrArg (2*·) pure))

#print axioms fermat_root_has_mixed_shift

#print axioms pure_shift_order_bound

#print axioms pure_shift_cost
