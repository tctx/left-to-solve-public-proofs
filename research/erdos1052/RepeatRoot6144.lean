import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic.NormNum.Prime

/-- A power-of-two valuation certificate for e and the ordinary
modulo-three root class give a lower bound for each repeated-source root. -/
theorem repeated_root_6144 {z e p : ℕ} (ed : 1024∣e) (hp : p.Prime)
    (p2 : p≠2) (dvd : p∣1+z^e) (r : p%3=1) :
    p%6144=1 ∧ 12289≤p := by
  obtain ⟨u,rfl⟩ := ed
  have seed : p ∣ (z^u)^(2^10)+1 := by
    rw [← pow_mul,show u*2^10=1024*u by omega,Nat.add_comm]
    exact dvd
  obtain ⟨v,hv⟩ := Nat.pow_pow_add_primeFactors_one_lt hp p2 seed
  have cls : p=v*2048+1 := hv
  have mod : p%6144=1 := by omega
  refine ⟨mod,?_⟩
  have large := hp.one_lt
  by_contra! bad
  have only : p=6145 := by omega
  rw [only] at hp
  norm_num at hp
#print axioms repeated_root_6144
