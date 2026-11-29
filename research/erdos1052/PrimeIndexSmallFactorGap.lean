import Mathlib

namespace PrimeIndexSmallFactorGap

/-- At any displayed vertex of the first eight-edge block, every odd
prime dividing F−1 is absent from the shift. -/
theorem no_shift_factor {q f x j : ℕ} (prime : q.Prime) (oddq : q≠2)
    (start : 0<x) (block : 2^j*(x-1)=f-1)
    (fixed : q∣f-1) : ¬q∣x+1 := by
  have divisor : q∣2^j*(x-1) := block ▸ fixed
  have shift : q∣x-1 := (prime.dvd_mul.mp divisor).resolve_left
    (fun h => oddq ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow h)))
  intro plus
  have d := Nat.dvd_sub plus shift
  have eq : (x+1)-(x-1)=2 := by omega
  exact oddq ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (eq ▸ d))

/-- Fermat's theorem supplies the fixed residue at any odd prime other
than 257 whose multiplicative group order divides the index minus one. -/
theorem initial_fixed {q f l : ℕ} (prime : q.Prime) (oddq : q≠2)
    (away : q≠257) (pos : 0<l) (fpos : 0<f)
    (period : q-1∣l-1) (seed : 257*f=256^l+1) : q∣f-1 := by
  have nd : ¬q∣256 := by
    intro h
    have h' : q∣2^8 := h
    exact oddq ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow h'))
  have c := Nat.ModEq.pow_totient (prime.coprime_iff_not_dvd.mpr nd).symm
  rw [Nat.totient_prime prime] at c
  obtain ⟨k,eq⟩ := period
  have h : 256^l ≡ 256 [MOD q] := by
    have ex : l=(q-1)*k+1 := by omega
    rw [ex,pow_succ,pow_mul]
    simpa using (c.pow k).mul_right 256
  have h' : 257*f ≡ 257*1 [MOD q] := by
    rw [seed]; exact h.add_right 1
  have co : Nat.Coprime q 257 := (Nat.coprime_primes prime (by norm_num : Nat.Prime 257)).mpr away
  have reduced := Nat.ModEq.cancel_left_of_coprime co h'
  change f%q=1%q at reduced
  have qmin := prime.two_le
  have z : f%q=1 := by rwa [Nat.mod_eq_of_lt (by omega : 1<q)] at reduced
  exact ⟨f/q,by have := Nat.mod_add_div f q; omega⟩

#print axioms initial_fixed
#print axioms no_shift_factor
end PrimeIndexSmallFactorGap
