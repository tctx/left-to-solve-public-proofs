import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum.Prime

set_option maxRecDepth 20000

private theorem residue_factor (w : ℕ) : w%3=2 → ∃ p : ℕ, p.Prime ∧ p∣w ∧ p%3=2 := by
  induction w using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a prime ih =>
    intro rem
    by_cases hp : p%3=2
    · exact ⟨p,prime,dvd_mul_right _ _,hp⟩
    have ha : a%3=2 := by
      by_contra hn
      have small := Nat.mul_le_mul (show p%3≤1 by omega) (show a%3≤1 by omega)
      rw [Nat.mul_mod] at rem
      omega
    obtain ⟨q,hq,dq,rq⟩ := ih ha
    exact ⟨q,hq,dvd_mul_of_dvd_right dq _,rq⟩

theorem exclude_index {n z e k w : ℕ}
    (ban : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ z → p%3=2 → ¬p∣n)
    (seed : z^e+1∣2*n) (factor : w∣z^k+1) (res : w%3=2)
    (oddw : ¬2∣w) (five : ¬5∣w) (exceptional : ¬z∣w) (dk : k∣e) : 2*k∣e := by
  by_contra no
  obtain ⟨u,hu⟩ := dk
  have ou : Odd u := by
    apply Nat.odd_iff.mpr
    by_contra h
    have ue : 2∣u := by omega
    exact no (hu ▸ (by simpa only [Nat.mul_comm 2 k] using Nat.mul_dvd_mul_left k ue))
  obtain ⟨p,pp,pw,rp⟩ := residue_factor w res
  have lifted : z^k+1 ∣ z^e+1 := by
    rw [hu,pow_mul]
    simpa using ou.nat_add_dvd_pow_add_pow (z^k) 1
  have p2 : p≠2 := fun h => oddw (h ▸ pw)
  have cn : Nat.Coprime p 2 := pp.coprime_iff_not_dvd.mpr (fun d => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d))
  exact ban p pp p2 (fun h => five (h ▸ pw)) (fun h => exceptional (h ▸ pw)) rp
    (cn.dvd_of_dvd_mul_left (pw.trans (factor.trans (lifted.trans seed))))



private def exponentBits : List Bool → ℕ
  | [] => 0
  | b::bs => 2*exponentBits bs + (if b then 1 else 0)

private def modBits (z m : ℕ) : List Bool → ℕ
  | [] => 1
  | b::bs =>
    let r := modBits z m bs
    (r*r*(if b then z else 1))%m

private theorem bits_correct (z m : ℕ) (bs : List Bool) :
    z^(exponentBits bs) ≡ modBits z m bs [MOD m] := by
  induction bs with
  | nil => simp only [exponentBits,modBits,pow_zero]; exact Nat.ModEq.refl 1
  | cons b bs ih =>
    cases b
    · simp only [exponentBits,modBits,Bool.false_eq_true,ite_false,Nat.add_zero,Nat.mul_one]
      rw [two_mul,pow_add]
      exact (ih.mul ih).trans (Nat.mod_modEq _ _).symm
    · simp only [exponentBits,modBits,ite_true]
      rw [pow_succ,two_mul,pow_add]
      exact ((ih.mul ih).mul (Nat.ModEq.refl z)).trans (Nat.mod_modEq _ _).symm
private theorem large_companion : 257^11957248 ≡ 2195542048768 [MOD 2195542048769] := by
  let bs : List Bool := [false,false,false,false,false,false,false,false,false,false,true,false,true,true,true,false,false,true,true,false,true,true,false,true]
  have h := bits_correct 257 2195542048769 bs
  rw [show exponentBits bs=11957248 by decide, show modBits 257 2195542048769 bs=2195542048768 by decide] at h
  exact h

theorem exclude_257_companion_index {n e : ℕ}
    (ban : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 257 → p%3=2 → ¬p∣n)
    (seed : 257^e+1∣2*n) (dk : 11957248∣e) : 23914496∣e := by
  apply exclude_index (w:=2195542048769) ban seed _ (by decide) (by decide) (by decide) (by decide) dk
  apply Nat.modEq_zero_iff_dvd.mp
  exact (large_companion.add (Nat.ModEq.refl 1)).trans (by decide)

#print axioms exclude_257_companion_index

private theorem root_mod_23914496 : 257^23914496 ≡ 1 [MOD 143486977] := by
  let bs : List Bool := [false,false,false,false,false,false,false,false,false,false,false,true,false,true,true,true,false,false,true,true,false,true,true,false,true]
  have h := bits_correct 257 143486977 bs
  rw [show exponentBits bs=23914496 by decide, show modBits 257 143486977 bs=1 by decide] at h
  exact h

private theorem root_mod_11957248 : 257^11957248 ≡ 143486976 [MOD 143486977] := by
  let bs : List Bool := [false,false,false,false,false,false,false,false,false,false,true,false,true,true,true,false,false,true,true,false,true,true,false,true]
  have h := bits_correct 257 143486977 bs
  rw [show exponentBits bs=11957248 by decide, show modBits 257 143486977 bs=143486976 by decide] at h
  exact h

private theorem root_mod_2048 : 257^2048 ≡ 107058685 [MOD 143486977] := by
  let bs : List Bool := [false,false,false,false,false,false,false,false,false,false,false,true]
  have h := bits_correct 257 143486977 bs
  rw [show exponentBits bs=2048 by decide, show modBits 257 143486977 bs=107058685 by decide] at h
  exact h

private theorem cast_power {b m k r : ℕ} (h : b^k ≡ r [MOD m]) :
    (b : ZMod m)^k = (r : ZMod m) := by
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

private theorem check_order {M : Type*} [Monoid M] {x : M}
    (full : x^23914496=1) (half : x^11957248≠1) (small : x^2048≠1) :
    orderOf x=23914496 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) full
  intro q pr hd
  rw [show 23914496=2^11*11677 by decide] at hd
  rcases pr.dvd_mul.mp hd with h|h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h)
    exact half
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq pr (show Nat.Prime 11677 by norm_num)).mp h
    exact small

private theorem power_not_one {b m k r : ℕ} (h : b^k ≡ r [MOD m]) (hr : ¬r ≡ 1 [MOD m]) :
    (b : ZMod m)^k≠1 := by
  intro eq
  apply hr
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [←cast_power h,eq,Nat.cast_one]

theorem companion_order : orderOf ((257:ℕ) : ZMod 143486977) = 23914496 :=
  check_order (x:=((257:ℕ) : ZMod 143486977))
    ((cast_power root_mod_23914496).trans Nat.cast_one)
    (power_not_one root_mod_11957248 (by decide))
    (power_not_one root_mod_2048 (by decide))

theorem excluded_257_root {n e : ℕ}
    (ban : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 257 → p%3=2 → ¬p∣n)
    (seed : 257^e+1∣2*n) : ¬143486977∣257^e+1 := by
  intro hp
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hp
  push_cast at z
  have neg := eq_neg_of_add_eq_zero_left z
  have sq : (257:ZMod 143486977)^(2*e)=1 := by rw [two_mul,pow_add,neg]; ring
  have ord : orderOf (257:ZMod 143486977)=23914496 := companion_order
  have twice : orderOf (257:ZMod 143486977) ∣ 2*e := orderOf_dvd_of_pow_eq_one sq
  rw [ord] at twice
  have dk : 11957248∣e := by omega
  have full := exclude_257_companion_index ban seed dk
  rw [←ord] at full
  have one := orderOf_dvd_iff_pow_eq_one.mp full
  rw [one] at z
  exact (by decide : (1:ZMod 143486977)+1≠0) z

#print axioms excluded_257_root
