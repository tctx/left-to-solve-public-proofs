import ActualRadicalCyclotomicEnvelope

/-! Uniform normalization for every odd-index repeated-source fibre, including indices divisible by three. -/
namespace RepeatedUniformEnvelope
open Finset BinaryFibreFactorization ArithmeticFunction

theorem envelope {b d : ℕ} (base : 4≤b) (odd : Odd d) :
    let γ : ℚ := (fibre b d : ℚ)/(b:ℚ)^d.totient
    1-1/((b:ℚ)-1)≤γ ∧ γ≤1+1/((b:ℚ)-2) := by
  let y : ℚ := 1/b
  let T := d.divisors.filter fun t => moebius (d/t)≠0
  let f := fun t : ℕ => (1+y^t)^moebius (d/t)
  have b4 : (4:ℚ)≤b := by exact_mod_cast base
  have bp : 0<(b:ℚ) := by linarith
  have pos : 0≤y := (one_div_pos.mpr bp).le
  have small : y<1 := (div_lt_one bp).mpr (by linarith)
  have above : ∀t∈T,1≤t := fun t h=>Nat.pos_of_mem_divisors (mem_filter.mp h).1
  have forms (t) (h:t∈T) : f t=1+y^t ∨ f t=(1+y^t)⁻¹ := by
    rcases moebius_ne_zero_iff_eq_or.mp (mem_filter.mp h).2 with h|h
    · exact Or.inl (by simp [f,h])
    · exact Or.inr (by simp [f,h])
  have mass : y^1/(1-y)=1/((b:ℚ)-1) := by
    dsimp [y]; field_simp <;> ring
  have budget : y^1/(1-y)<1 := by rw [mass]; exact (div_lt_one (by linarith)).mpr (by linarith)
  have eq : ∏t∈T,f t=∏t∈d.divisors,f t := by
    apply prod_subset (filter_subset _ _)
    intro t ht skip
    have z : moebius (d/t)=0 := by simpa [T,ht] using skip
    simp [f,z]
  obtain ⟨lo,hi⟩ := FibreEnvelope.sparse_signed_product T 1 above pos small budget f forms
  rw [mass,eq] at lo hi
  have upper : (1:ℚ)/(1-1/((b:ℚ)-1))=1+1/((b:ℚ)-2) := by
    have nz1 : (b:ℚ)-1≠0 := by linarith
    have nz2 : (b:ℚ)-2≠0 := by linarith
    have rem : 1-1/((b:ℚ)-1)=((b:ℚ)-2)/(b-1) := by
      apply (eq_div_iff nz1).2
      rw [sub_mul,one_mul,div_mul_cancel₀ _ nz1]
      ring
    rw [rem,div_div_eq_mul_div,one_mul]
    apply (div_eq_iff nz2).2
    rw [add_mul,one_mul,div_mul_cancel₀ _ nz2]
    ring
  change _ ≤ (fibre b d:ℚ)/(b:ℚ)^d.totient ∧ (fibre b d:ℚ)/(b:ℚ)^d.totient ≤ _
  rw [FibreEnvelope.normalized_cyclotomic (by omega : 1<b) odd]
  exact ⟨lo,hi.trans upper.le⟩

theorem within_two_over_base {b d : ℕ} (base : 4≤b) (odd : Odd d) :
    |(fibre b d : ℚ)/(b:ℚ)^d.totient-1|≤2/(b:ℚ) := by
  obtain ⟨lo,hi⟩ := envelope base odd
  have b4 : (4:ℚ)≤b := by exact_mod_cast base
  have lower : (1:ℚ)/((b:ℚ)-1)≤2/b := (div_le_div_iff₀ (by linarith) (by linarith)).2 (by linarith)
  have upper : (1:ℚ)/((b:ℚ)-2)≤2/b := (div_le_div_iff₀ (by linarith) (by linarith)).2 (by linarith)
  apply abs_le.mpr
  constructor <;> linarith

theorem repeated_precision {k d : ℕ} (level : 4≤k) (odd : Odd d) :
    let b := 257^(2^k)
    |(fibre b d : ℚ)/(b:ℚ)^d.totient-1|≤1/2^84 := by
  let b := 257^(2^k)
  have exp : 16≤2^k := (Nat.pow_le_pow_right (by decide : 0<2) level : 2^4≤2^k)
  have huge : 2^85≤b := (by decide : 2^85≤257^16).trans (Nat.pow_le_pow_right (by decide) exp)
  have b4 : 4≤b := (by decide : 4≤2^85).trans huge
  refine (within_two_over_base b4 odd).trans ?_
  have bound : (2:ℚ)^85≤b := by exact_mod_cast huge
  apply (div_le_div_iff₀ (by positivity : (0:ℚ)<b) (by norm_num)).2
  linarith

#print axioms envelope
#print axioms within_two_over_base
#print axioms repeated_precision
end RepeatedUniformEnvelope
