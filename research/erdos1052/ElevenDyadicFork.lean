import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum

/-! A reusable modular cutoff for prime paths below cyclotomic source labels.
Every prime-power label other than the first is 1 modulo 257. -/
namespace ElevenDyadicFork

private theorem hits : (List.range 11).all (fun h => h == 0 ||
    (List.range 10).any (fun s => (2^(s+2)*257*h+1)%11 == 0)) = true := by decide +kernel

/-- Of the ten potential unary-chain vertices p_s, some is composite.
The top is 1+2048*257*h, and every transition halves p_s+1. -/
theorem composite_on_path {h : ℕ} (nonzero : h%11≠0) :
    ∃ s < 10, ¬ Nat.Prime (2^(s+2)*257*h+1) := by
  have tested := List.all_eq_true.mp hits (h%11) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at tested
  obtain ⟨s,hs,hzero⟩ := tested.resolve_left nonzero
  refine ⟨s,List.mem_range.mp hs,?_⟩
  intro hp
  have heq : (2^(s+2)*257*h+1)%11 = 0 := by
    simpa only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod] using hzero
  have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp).mp (Nat.dvd_of_mod_eq_zero heq)
  have four : 4 ∣ 2^(s+2)*257*h := by
    refine ⟨2^s*257*h,?_⟩
    rw [pow_add]
    simp only [show (2:ℕ)^2=4 by decide]
    ac_rfl
  omega

#print axioms composite_on_path
end ElevenDyadicFork
