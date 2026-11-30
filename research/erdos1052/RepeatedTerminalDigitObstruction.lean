import RepeatedFibreFirstDigit

/-! Distinct terminal factors cannot produce the first 257-adic digit of an odd-label cyclotomic fibre. -/
namespace RepeatedTerminalDigitObstruction
open Finset BinaryFibreFactorization ArithmeticFunction UniqueFactorizationMonoid

private theorem kill {j n : ℕ} (larger : j<n) :
    (257 : ZMod (257^(j+1)))^n=0 := by
  obtain ⟨s,hs⟩ : ∃s,n=(j+1)+s := ⟨n-(j+1),by omega⟩
  have top : (257 : ZMod (257^(j+1)))^(j+1)=0 := by
    exact_mod_cast (ZMod.natCast_self (257^(j+1)))
  rw [hs,pow_add (257:ZMod (257^(j+1))) (j+1) s,top,zero_mul]

private theorem digit {j : ℕ} (u : ℤ) (zero : (u : ZMod (257^(j+1)))*257^j=0) :
    (257:ℤ)∣u := by
  have residue : ((u*257^j:ℤ):ZMod (257^(j+1)))=0 := by exact_mod_cast zero
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp residue
  push_cast at dvd
  rw [pow_succ,mul_comm (257^j:ℤ) 257] at dvd
  exact (mul_dvd_mul_iff_right (by positivity : (257:ℤ)^j≠0)).mp dvd

private theorem unequal {r s : ℕ} {u : ℤ} (unit : u=1 ∨ u= -1)
    (eq : (u:ZMod (257^(min r s+1)))*257^r= -2*(257:ZMod (257^(min r s+1)))^s) : False := by
  rcases lt_trichotomy r s with lt|same|gt
  · rw [min_eq_left lt.le] at eq
    rw [kill lt,mul_zero] at eq
    have dv:=digit u eq
    rcases unit with rfl|rfl <;> norm_num at dv
  · subst s
    rw [min_self] at eq
    have z : ((u+2:ℤ):ZMod (257^(r+1)))*257^r=0 := by push_cast; linear_combination eq
    have dv:=digit (u+2) z
    rcases unit with rfl|rfl <;> norm_num at dv
  · rw [min_eq_right gt.le] at eq
    rw [kill gt,mul_zero] at eq
    have dv:=digit (j:=s) (-2) (by exact_mod_cast eq.symm)
    norm_num at dv

theorem exclude {k d : ℕ} (odd : Odd d) (hd : 1<d) (R : Finset ℕ)
    (form : ∀p∈R,∃c : ℕ,0<c ∧ p+1=2*257^c) :
    fibre (257^(2^k)) d ≠ ∏p∈R,p := by
  classical
  intro same
  choose! c positive shape using form
  let b := 257^(2^k)
  have big : 1<b := lt_of_lt_of_le (by decide : 1<257) (Nat.le_pow (by positivity))
  have nonempty : R.Nonempty := by
    by_contra! h
    have val := one_lt_fibre big (by omega : 0<d)
    change 1<fibre (257^(2^k)) d at val
    simp [h,same] at val
  obtain ⟨p0,h0,least⟩ := R.exists_min_image c nonempty
  let s := c p0
  let r := 2^k*(d/radical d)
  have dpos : 0<d := by omega
  have radpos : 0<d/radical d := Nat.div_pos (Nat.le_of_dvd dpos radical_dvd_self) (Nat.pos_of_ne_zero (radical_ne_zero))
  have rpos : 0<r := Nat.mul_pos (by positivity) radpos
  have spos : 0<s := positive p0 h0
  let m := min r s
  let A := ZMod (257^(m+1))
  have bound {n : ℕ} (hn : m<n) : (257:A)^n=0 := kill hn
  have cstrict {p} (hp:p∈R) (ne:p≠p0) : s<c p := by
    have le:=least p hp
    apply lt_of_le_of_ne le
    intro eq
    have hi:=shape p hp
    rw [←eq] at hi
    have first:=shape p0 h0
    omega
  have even : Even R.card := by
    have z0 : (257:ZMod 257)=0 := by decide +kernel
    have epos : 2^k≠0 := by positivity
    have square : (((257^(2^k):ℕ):ZMod 257))^2=0 := by simp [Nat.cast_pow,z0,epos]
    have lin := RepeatedFibreFirstDigit.linear (A:=ZMod 257) big square odd
    have one : ((fibre (257^(2^k)) d:ℕ):ZMod 257)=1 := by
      simpa [b,Nat.cast_pow,z0,epos] using lin
    rw [same,Nat.cast_prod] at one
    have neg (p) (hp:p∈R) : (p:ZMod 257)= -1 := by
      have h:=congrArg (Nat.cast (R:=ZMod 257)) (shape p hp)
      push_cast at h
      have z : (257:ZMod 257)^c p=0 := by rw [z0,zero_pow (ne_of_gt (positive p hp))]
      rw [z] at h
      linear_combination h
    have pol : (-1:ZMod 257)^R.card=1 := by simpa only [prod_congr rfl neg,prod_const] using one
    rcases Nat.even_or_odd R.card with h|h
    · exact h
    · rw [h.neg_one_pow] at pol
      exact False.elim ((by decide : (-1:ZMod 257)≠1) pol)
  have castp (p) (hp:p∈R) : (p:A)= -(1-2*(257:A)^c p) := by
    let cast : ℕ →+* A := Nat.castRingHom A
    have h := congrArg cast (shape p hp)
    rw [map_add,map_one,map_mul,map_pow] at h
    change (p:A)+1=2*(257:A)^c p at h
    linear_combination h
  have terminal : ((∏p∈R,p:ℕ):A)=1-2*(257:A)^s := by
    rw [Nat.cast_prod,Finset.prod_congr rfl castp,Finset.prod_neg,even.neg_one_pow,one_mul]
    apply Finset.prod_eq_single p0
    · intro p hp ne
      rw [bound (lt_of_le_of_lt (min_le_right _ _) (cstrict hp ne))]
      ring
    · exact fun hn=>False.elim (hn h0)
  have repr : fibre (257^(2^k)) d=fibre (257^r) (radical d) := by
    rw [fibre_radical _ dpos,pow_mul]
  have sq : ((257^r:ℕ):A)^2=0 := by
    push_cast
    rw [←pow_mul]
    apply bound
    have := min_le_left r s
    dsimp [m]; omega
  have head := RepeatedFibreFirstDigit.linear (A:=A)
    (lt_of_lt_of_le (by decide : 1<257) (Nat.le_pow rpos)) sq (Odd.of_dvd_nat odd radical_dvd_self)
  rw [←repr,same,terminal,Nat.cast_pow,Nat.cast_ofNat] at head
  have h : (moebius (radical d):A)*257^r = -2*(257:A)^s := by linear_combination -head
  exact unequal (moebius_ne_zero_iff_eq_or.mp (moebius_ne_zero_iff_squarefree.mpr squarefree_radical)) h
#print axioms exclude
end RepeatedTerminalDigitObstruction
