import RepeatedNonleafRoots
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Quadratic reciprocity doubles the dyadic spacing of charged repeated-source roots. -/
namespace RepeatedChargedQuadratic

theorem square {p : ℕ} (pp : p.Prime) (p2 : p≠2) (charged : 257∣p+1) :
    IsSquare (257:ZMod p) := by
  letI : Fact p.Prime := ⟨pp⟩
  letI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  have nz : ((257:ℕ):ZMod p)≠0 := by
    intro z
    have dv := (ZMod.natCast_eq_zero_iff _ _).mp z
    have eq := (Nat.prime_dvd_prime_iff_eq pp (@Fact.out (Nat.Prime 257) _)).mp dv
    omega
  apply (legendreSym.eq_one_iff' p nz).mp
  rw [legendreSym.quadratic_reciprocity_one_mod_four (p:=257) (by decide) p2,
      legendreSym.mod 257 (p:ℤ)]
  have h : (p:ℤ)%257=256 := by omega
  rw [show ((257:ℕ):ℤ)=257 by rfl,h,show (256:ℤ)=16^2 by decide]
  exact legendreSym.sq_one' 257 (by decide)

theorem stronger {p k d : ℕ} (pp : p.Prime) (p2 : p≠2) (charged : 257∣p+1)
    (src : p∣257^(2^k*d)+1) : p≡1 [MOD 2^(k+2)] := by
  letI : NeZero p := ⟨pp.ne_zero⟩
  obtain ⟨x,hx⟩ := square pp p2 charged
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr src
  push_cast at h
  change (257:ZMod p)^(2^k*d)+1=0 at h
  rw [hx,←pow_two,←pow_mul] at h
  have ex : 2*(2^k*d)=d*2^(k+1) := by rw [pow_succ]; ring
  rw [ex,pow_mul] at h
  have div : p∣(x.val^d)^(2^(k+1))+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    simpa using h
  obtain ⟨t,eq⟩ := Nat.pow_pow_add_primeFactors_one_lt pp p2 div
  rw [eq]
  simp [Nat.ModEq,Nat.add_mod]
#print axioms square
#print axioms stronger
end RepeatedChargedQuadratic
