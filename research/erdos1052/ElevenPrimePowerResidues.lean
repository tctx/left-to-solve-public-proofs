import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Prime-power cyclotomic quotients of a dyadic power of 257. -/
namespace ElevenPrimePowerResidues

def fibre (k q j : ℕ) : ℕ :=
  let X : ℕ := 257^(2^k)
  (X^(q^j)+1)/(X^(q^(j-1))+1)

private theorem period (n : ℕ) : 257^n ≡ 257^(n%5) [MOD 11] := by
  have per : (257:ℕ)^5 ≡ 1 [MOD 11] := by decide
  have h := (per.pow (n/5)).mul_left (257^(n%5))
  simpa only [←pow_mul,←pow_add,one_pow,mul_one,Nat.mod_add_div] using h

private theorem distinguishes {a q : ℕ} (ha : ¬5∣a) (hq : q%5≠1) :
    ¬ 257^(a*q) ≡ 257^a [MOD 11] := by
  intro eq
  have h := (period (a*q)).symm.trans (eq.trans (period a))
  rw [Nat.mul_mod a q 5] at h
  have az : a%5≠0 := fun z => ha (Nat.dvd_of_mod_eq_zero z)
  generalize hx : a%5=x at h az
  generalize hy : q%5=y at h hq
  have xlt : x<5 := hx ▸ Nat.mod_lt _ (by decide)
  have ylt : y<5 := hy ▸ Nat.mod_lt _ (by decide)
  interval_cases x <;> interval_cases y <;> contradiction

private theorem dyadic {k : ℕ} (hk : 4≤k) : (257:ℕ)^(2^k) ≡ 1 [MOD 4096] := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
  have h : (257:ℕ)^(2^4) ≡ 1 [MOD 4096] := by decide
  simpa only [pow_add,pow_mul,one_pow] using h.pow (2^i)

theorem residues {k q j : ℕ} (hk : 4≤k) (pq : q.Prime) (odd : Odd q) (hj : 0<j)
    (branch : q%5=2 ∨ q%5=3 ∨ q%5=4 ∨ (q=5 ∧ j=1)) :
    fibre k q j % 11 ≠ 1 ∧ fibre k q j % 257 = 1 ∧ 2048 ∣ fibre k q j - 1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let a := 2^k*q^t
  let B := 257^a
  let F := (B^q+1)/(B+1)
  have fEq : fibre k q (t+1)=F := by
    simp only [fibre,F,B,a,Nat.add_sub_cancel,pow_succ q t,pow_mul]
  rw [fEq]
  have dv : B+1 ∣ B^q+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow B 1
  have prod : F*(B+1)=B^q+1 := Nat.div_mul_cancel dv
  have aq : 0<a := Nat.mul_pos (pow_pos (by decide) _) (pow_pos pq.pos _)
  have bz : B ≡ 0 [MOD 257] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 257 aq.ne')
  have bzq : B^q ≡ 0 [MOD 257] := by simpa [zero_pow pq.ne_zero] using bz.pow q
  have bdy : B ≡ 1 [MOD 4096] := by simpa only [B,a,pow_mul,one_pow] using (dyadic hk).pow (q^t)
  have bdyq : B^q ≡ 1 [MOD 4096] := by simpa only [one_pow] using bdy.pow q
  have combine {m z : ℕ} (d : B ≡ z [MOD m]) (n : B^q ≡ z [MOD m]) :
      F*(z+1) ≡ z+1 [MOD m] := ((d.add_right 1).mul_left F).symm.trans (prod ▸ n.add_right 1)
  have f257 := combine bz bzq
  have f2048 : F ≡ 1 [MOD 2048] := Nat.ModEq.mul_left_cancel' (by decide : 2≠0) (by
    change 2*F ≡ 2*1 [MOD 4096]
    simpa only [Nat.mul_comm F,Nat.mul_one] using combine bdy bdyq)
  have n5 : ¬5∣a := by
    intro d
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp d with h|h
    · exact (by decide : ¬5∣2) ((Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5)) h)
    · have hh := Nat.mod_eq_zero_of_dvd ((Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5)) h)
      rcases branch with hq|hq|hq|⟨hq,hj⟩
      · omega
      · omega
      · omega
      · have ht : t=0 := by omega
        rw [ht,pow_zero] at h
        exact (by decide : ¬5∣1) h
  refine ⟨?_,by simpa [Nat.ModEq] using f257,?_⟩
  · intro f
    have f11 : F ≡ 1 [MOD 11] := f
    have eq : B^q+1 ≡ B+1 [MOD 11] := by
      rw [←prod]
      simpa only [one_mul] using f11.mul_right (B+1)
    have eq' := Nat.ModEq.add_right_cancel' 1 eq
    apply distinguishes (a:=a) (q:=q) n5 (by rcases branch with h|h|h|⟨rfl,_⟩ <;> omega)
    simpa only [B,pow_mul] using eq'
  · change F%2048 = 1%2048 at f2048
    omega

#print axioms residues
end ElevenPrimePowerResidues
