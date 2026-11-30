import PrimeRayFiniteReturn
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.GroupWithZero.Units.Equiv

namespace PrimeRayReturn

private def prefixes {G : Type*} [Monoid G] (w : ℕ → G) : ℕ → G
  | 0 => 1
  | i+1 => w i * prefixes w i

/-- A ray of increasing odd primes has a nonrepeating finite prefix of shifts,
even after reducing shifts modulo the multiplicative order of two at its root. -/
theorem prime_prefix (p b : ℕ → ℕ) (pr : ∀ i, (p i).Prime) (inc : StrictMono p)
    (odd : 2 < p 0) (step : ∀ i, p (i+1)+1=2^(b i)*p i) :
    let h := orderOf (2 : ZMod (p 0))
    ∃ N : ℕ, 0<N ∧ ∀ t, 0<t → ¬ ∀ i<N, b (t+i)%h=b i%h := by
  classical
  letI : Fact (p 0).Prime := ⟨pr 0⟩
  have two : (2 : ZMod (p 0)) ≠ 0 := by
    intro hz
    have dv := (ZMod.natCast_eq_zero_iff 2 (p 0)).mp (by simpa using hz)
    exact (Nat.not_le_of_gt odd) (Nat.le_of_dvd (by decide) dv)
  let w (i : ℕ) : Equiv.Perm (ZMod (p 0)) :=
    (Equiv.mulLeft₀ ((2 : ZMod (p 0))^(b i)) (pow_ne_zero _ two)).trans (Equiv.subRight 1)
  have act : ∀ i, prefixes w i 0 = (p i : ZMod (p 0)) := by
    intro i
    induction i with
    | zero => simp [prefixes]
    | succ i ih =>
      change (2 : ZMod (p 0))^(b i) * prefixes w i 0 - 1 = _
      rw [ih]
      apply sub_eq_iff_eq_add.mpr
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
        congrArg (fun n : ℕ => (n : ZMod (p 0))) (step i).symm
  have avoids (i : ℕ) (pos : 0 < i) : prefixes w i ≠ 1 := by
    intro eq
    have zero : (p i : ZMod (p 0))=0 := by rw [← act i,eq]; rfl
    have dv := (ZMod.natCast_eq_zero_iff (p i) (p 0)).mp zero
    exact (inc pos).ne ((Nat.prime_dvd_prime_iff_eq (pr 0) (pr i)).mp dv)
  obtain ⟨N,pos,avoid⟩ := unique_prefix w (prefixes w) rfl (fun _=>rfl) avoids
  refine ⟨N,pos,?_⟩
  intro t ht periodic
  apply avoid t ht
  intro i hi
  have same := congrArg (fun n : ℕ => (2 : ZMod (p 0))^n) (periodic i hi)
  simp only [pow_mod_orderOf] at same
  apply Equiv.ext
  intro x
  change (2 : ZMod (p 0))^(b (t+i))*x-1 = 2^(b i)*x-1
  rw [same]

theorem prime_suffix (p b : ℕ → ℕ) (pr : ∀ i, (p i).Prime) (inc : StrictMono p)
    (odd : 2<p 0) (step : ∀ i, p (i+1)+1=2^(b i)*p i) (s : ℕ) :
    let h := orderOf (2 : ZMod (p s))
    ∃ N : ℕ, 0<N ∧ ∀ t, 0<t → ¬ ∀ i<N, b (s+(t+i))%h=b (s+i)%h := by
  simpa only [Nat.add_zero] using prime_prefix (fun i=>p (s+i)) (fun i=>b (s+i))
    (fun i=>pr (s+i)) (fun _ _ hi=>inc (Nat.add_lt_add_left hi s))
    (by simpa using odd.trans_le (inc.monotone (Nat.zero_le s)))
    (fun i=>step (s+i))

#print axioms prime_suffix
end PrimeRayReturn
