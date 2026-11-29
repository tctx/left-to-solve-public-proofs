import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.LinearCombination

namespace GreedySourceOrder

/-- Every ordinary prime over a prime index has exact binary order 16 times
that index. This applies to every factor, including nonmaximal ones. -/
theorem exact_order {l r : ℕ} (hl : l.Prime) (hr : r.Prime)
    (r2 : r≠2) (r257 : r≠257) (div : r∣256^l+1) :
    orderOf (2:ZMod r)=16*l ∧ 16*l∣r-1 := by
  letI : Fact r.Prime := ⟨hr⟩
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at z
  have e256 : (2:ZMod r)^8=256 := by norm_num
  have minus : (2:ZMod r)^(8*l)= -1 := by
    rw [pow_mul,e256]
    exact eq_neg_of_add_eq_zero_left z
  have minus_ne : (-1:ZMod r) ≠ 1 := by
    intro eq
    apply r2
    apply (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    change (2:ZMod r)=0
    linear_combination -eq
  have period : (2:ZMod r)^(16*l)=1 := by
    rw [show 16*l=(8*l)*2 by omega,pow_mul,minus]
    norm_num
  have order : orderOf (2:ZMod r)=16*l := by
    apply orderOf_eq_of_pow_and_pow_div_prime (Nat.mul_pos (by decide) hl.pos) period
    intro p hp dp
    rcases hp.dvd_mul.mp dp with h2|hL
    · have dpow : p∣2^4 := h2
      have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow dpow)
      subst p
      rw [show 16*l/2=8*l by omega,minus]
      exact minus_ne
    · have peq := (Nat.prime_dvd_prime_iff_eq hp hl).mp hL
      rw [peq,Nat.mul_div_cancel _ hl.pos]
      intro eq
      have sq : ((2:ZMod r)^8)^2=1 := by simpa only [←pow_mul] using eq
      rcases sq_eq_one_iff.mp sq with pos|neg
      · have pow : (2:ZMod r)^(8*l)=1 := by rw [pow_mul,pos,one_pow]
        exact minus_ne (minus.symm.trans pow)
      · apply r257
        apply (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 257)).mp
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        change (257:ZMod r)=0
        rw [e256] at neg
        linear_combination neg
  refine ⟨order,?_⟩
  rw [←order]
  apply orderOf_dvd_of_pow_eq_one
  apply ZMod.pow_card_sub_one_eq_one
  intro eq
  rw [eq,zero_pow (Nat.mul_pos (by decide : 0<16) hl.pos).ne'] at period
  exact zero_ne_one period

/-- As 2 is a quadratic residue at such a root, the full prime congruence
is actually 1 modulo 32 times the index. -/
theorem root_congruence {l r : ℕ} (hl : l.Prime) (hr : r.Prime)
    (r2 : r≠2) (r257 : r≠257) (div : r∣256^l+1) : 32*l∣r-1 := by
  letI : Fact r.Prime := ⟨hr⟩
  obtain ⟨ord,d⟩ := exact_order hl hr r2 r257 div
  have dv8 : 8∣r-1 := (show 8∣16*l from ⟨2*l, by omega⟩).trans d
  have residue : r%8=1 := by have := hr.two_le; omega
  obtain ⟨x,hx⟩ := (ZMod.exists_sq_eq_two_iff r2).mpr (Or.inl residue)
  have xn : x≠0 := by
    intro zero
    rw [zero,zero_mul] at hx
    apply r2
    exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp hx)
  have half := ZMod.pow_card_sub_one_eq_one xn
  have eq : (2:ZMod r)^((r-1)/2)=1 := by
    rw [hx,←sq x,←pow_mul]
    rwa [show 2*((r-1)/2)=r-1 by omega]
  have divides := orderOf_dvd_of_pow_eq_one eq
  rw [ord] at divides
  obtain ⟨k,hk⟩ := divides
  refine ⟨k,?_⟩
  calc
    r-1=2*((r-1)/2) := by omega
    _ = 2*(16*l*k) := by rw [hk]
    _ = 32*l*k := by ring

#print axioms root_congruence
#print axioms exact_order
end GreedySourceOrder
