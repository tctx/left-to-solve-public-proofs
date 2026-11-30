import JointClosedCut

/-! A least ordinary child at an anchor is either its unique odd factor
apart from 257, or the anchor pays for two ordinary factors of at least that size. -/
namespace K19LeastChild
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem shape {p q : ℕ} (prime : p.Prime) (odd : p≠2)
    (child : q.Prime) (q2 : q≠2) (divides : q∣p+1) (single : ¬q*q∣p+1)
    (least : ∀r:ℕ,r.Prime → r≠2 → r≠257 → r∣p+1 → q≤r) :
    (∃k j:ℕ,0<k ∧ p+1=2^k*257^j*q) ∨ 2*q*q≤p+1 := by
  have two : 2∣p+1 := by
    obtain ⟨a,ha⟩ := prime.odd_of_ne_two odd
    exact ⟨a+1,by omega⟩
  by_cases another : ∃r:ℕ,r.Prime ∧ r≠2 ∧ r≠257 ∧ r∣p+1 ∧ r≠q
  · obtain ⟨r,hr,hr2,hrz,dr,ne⟩ := another
    have qr : q*r∣p+1 :=
      ((Nat.coprime_primes child hr).mpr (Ne.symm ne)).mul_dvd_of_dvd_of_dvd divides dr
    have cop := ((Nat.coprime_primes Nat.prime_two child).mpr (Ne.symm q2)).mul_right
      ((Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2))
    have bound := Nat.le_of_dvd (Nat.succ_pos p) (cop.mul_dvd_of_dvd_of_dvd two qr)
    have sm := least r hr hr2 hrz dr
    exact Or.inr ((Nat.mul_le_mul_left (2*q) sm).trans (by simpa only [Nat.mul_assoc] using bound))
  · obtain ⟨m,hm⟩ := divides
    have nz : m≠0 := by intro z; simp [z] at hm
    obtain ⟨k,j,eq⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=m) (z:=257) nz (by
      intro r hr hr2 dr
      by_contra neq
      have dp : r∣p+1 := hm ▸ dr.trans (dvd_mul_left m q)
      by_cases same : r=q
      · subst r
        exact single (hm ▸ Nat.mul_dvd_mul_left q dr)
      · exact another ⟨r,hr,hr2,neq,dp,same⟩)
    have fac : p+1=2^k*257^j*q := by rw [hm,eq,Nat.mul_comm q]
    refine Or.inl ⟨k,j,?_,fac⟩
    by_contra! zero
    have z : k=0 := by omega
    rw [z,pow_zero,one_mul] at fac
    have oddprod := (Odd.pow (by decide : Odd 257) (n:=j)).mul (child.odd_of_ne_two q2)
    obtain ⟨x,hx⟩ := oddprod
    obtain ⟨y,hy⟩ := two
    omega
#print axioms shape
end K19LeastChild
