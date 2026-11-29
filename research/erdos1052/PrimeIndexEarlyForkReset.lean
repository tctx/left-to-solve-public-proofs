import PrimeQuotientShiftObstructions

/-! The reset after eight pure edges is impossible on the displayed
index progression; the argument uses actual uniqueness of suppliers. -/
namespace PrimeIndexEarlyForkReset
open Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

private theorem negative_factor (w : ℕ) : w%3=2 → ∃p : ℕ, p.Prime ∧ p∣w ∧ p%3=2 := by
  induction w using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a pp ih =>
    intro mod
    by_cases pneg : p%3=2
    · exact ⟨p,pp,dvd_mul_right _ _,pneg⟩
    have aneg : a%3=2 := by
      by_contra ha
      have bound := Nat.mul_le_mul (show p%3≤1 by omega) (show a%3≤1 by omega)
      rw [Nat.mul_mod] at mod
      omega
    obtain ⟨q,qp,qd,qr⟩ := ih aneg
    exact ⟨q,qp,dvd_mul_of_dvd_right qd _,qr⟩

theorem reset_excluded {m e s y : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^m+1)*(1+257^e)*(∏p∈P,(p+1))=2^(m+1)*257^e*(∏p∈P,p))
    (h5 : 5∈P) (hs : 0<s) (seed : 257*y=256^s+1)
    (period : 132098∣s+1) : y∉P := by
  have z : 256^(s+1) ≡ 1 [MOD 16974593] := by
    obtain ⟨k,hk⟩ := period
    have base : 256^132098 ≡ 1 [MOD 16974593] := by decide +kernel
    rw [hk,pow_mul]
    simpa using base.pow k
  have mul : 257*(256*y)=256^(s+1)+256 := by rw [pow_succ]; clear * - seed; omega
  have reduced : 256*y ≡ 1 [MOD 66049] := by
    apply Nat.ModEq.mul_left_cancel' (c:=257) (by decide)
    rw [mul]
    exact z.add_right 256
  have yr : y%66049=65791 :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 66049 256=1)
      (reduced.trans (by decide : 1 ≡ 256*65791 [MOD 66049]))
  have three := (show 256≡1 [MOD 3] by decide).pow s
  have five := (show 256≡1 [MOD 5] by decide).pow s
  simp only [one_pow] at three five
  change 256^s%3=1 at three
  change 256^s%5=1 at five
  have divfour : 4∣256^s := (show 4∣256 by decide).trans (dvd_pow_self _ hs.ne')
  have yfour : y%4=1 := by clear * - seed divfour; omega
  have ythree : y%3=1 := by clear * - seed three; omega
  have yfive : y%5=1 := by clear * - seed five; omega
  have mark : 257∣y+1 := by clear * - yr; omega
  have one : ¬66049∣y+1 := by clear * - yr; omega
  let u := (y+1)/514
  have split : y+1=514*u := by dsimp [u]; clear * - yfour mark; omega
  have mod_u : u%3=2 := by clear * - ythree split; omega
  obtain ⟨q,qp,qd,neg⟩ := negative_factor u mod_u
  have total : q∣y+1 := split ▸ dvd_mul_of_dvd_right qd _
  intro hy
  apply PrimeQuotientShiftObstructions.exclusions hP bal h5 hy qp _ _ _ neg total
  · rintro rfl
    clear * - split qd yfour; omega
  · rintro rfl
    clear * - total yfive; omega
  · rintro rfl
    clear * - split qd one; omega

#print axioms reset_excluded
end PrimeIndexEarlyForkReset
