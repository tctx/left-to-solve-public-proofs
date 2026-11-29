import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
The divisor-indexed fibres are the absolute cyclotomic values used in
`MixedCyclotomicFibers.lean`. Evaluation and cancellation follow its
`cyclotomic_half_dvd` argument, applied here to the complete product.
-/
namespace BinaryFibreFactorization
open Finset Polynomial

noncomputable def fibre (b d : ℕ) : ℕ := ((cyclotomic (2*d) ℤ).eval (b : ℤ)).natAbs

private theorem natAbs_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [prod_insert ha, Int.natAbs_mul, ih]

/-- For odd `m`, the divisors introduced by doubling `m` are `2*d` with `d ∣ m`. -/
theorem new_divisors {m : ℕ} (hm : Odd m) :
    (2*m).divisors \ m.divisors = m.divisors.image (2*·) := by
  have hm0 : m ≠ 0 := by obtain ⟨k,hk⟩ := hm; omega
  have h2m : 2*m ≠ 0 := by omega
  ext x
  simp only [mem_sdiff, mem_image]
  constructor
  · rintro ⟨hxm,hn⟩
    have hx : 2 ∣ x := by
      by_contra h
      have odd : Odd x := Nat.not_even_iff_odd.mp (by simpa only [even_iff_two_dvd] using h)
      exact hn (Nat.mem_divisors.mpr ⟨(Nat.coprime_two_right.mpr odd).dvd_of_dvd_mul_left
        (Nat.dvd_of_mem_divisors hxm),hm0⟩)
    obtain ⟨d,rfl⟩ := hx
    exact ⟨d,Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
      (Nat.dvd_of_mem_divisors hxm),hm0⟩,rfl⟩
  · rintro ⟨d,hd,rfl⟩
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors hd),h2m⟩,?_⟩
    intro h
    have two : 2 ∣ m := (dvd_mul_right 2 d).trans (Nat.dvd_of_mem_divisors h)
    obtain ⟨t,ht⟩ := hm
    omega

/-- Exact factorization of the odd-exponent shifted power. -/
theorem product_fibres {b m : ℕ} (hb : 1<b) (hm : Odd m) :
    b^m+1 = ∏ d ∈ m.divisors, fibre b d := by
  have hm0 : m ≠ 0 := by obtain ⟨k,hk⟩ := hm; omega
  have h := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
    (dvd_mul_left m 2) (by omega : 2*m ≠ 0)
  rw [new_divisors hm, Finset.prod_image (by intro x _ y _ h; dsimp at h; omega)] at h
  have value := congrArg (Polynomial.eval (b:ℤ)) h
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one,eval_prod] at value
  have nz : (b:ℤ)^m-1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (Nat.one_lt_pow hm0 hb).ne'
  have cancel : (b:ℤ)^m+1 = ∏ d ∈ m.divisors, (cyclotomic (2*d) ℤ).eval (b:ℤ) := by
    apply mul_left_cancel₀ nz
    rw [value,two_mul,pow_add]
    ring
  have valueAbs := congrArg Int.natAbs cancel
  calc
    b^m+1 = ((b^m+1 : ℕ) : ℤ).natAbs := (Int.natAbs_natCast _).symm
    _ = ((b:ℤ)^m+1).natAbs := by simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    _ = _ := valueAbs.trans (natAbs_prod _ _)

/-- The binary seed in the 257 branch. -/
theorem binary_seed {m : ℕ} (hm : Odd m) :
    256^m+1 = ∏ d ∈ m.divisors, fibre 256 d := product_fibres (by decide) hm

/-- The distinguished label supplies exactly the seed prime at base 256. -/
theorem fibre_one {b : ℕ} (hb : 1<b) : fibre b 1 = b+1 := by
  simpa using (product_fibres hb (show Odd 1 by decide)).symm

/-- Each positive label has a nontrivial fibre. -/
theorem one_lt_fibre {b d : ℕ} (hb : 1<b) (hd : 0<d) : 1 < fibre b d := by
  have bound := sub_one_pow_totient_lt_natAbs_cyclotomic_eval
    (show 1<2*d by omega) (show b≠1 by omega)
  have nonzero : 0 < (b-1)^(2*d).totient := pow_pos (by omega) _
  exact (show 1 ≤ (b-1)^(2*d).totient by omega).trans_lt bound

/-- Different divisor labels have coprime fibres in a squarefree seed. -/
theorem coprime_fibres {b m d e : ℕ} (hb : 1<b) (hm : Odd m)
    (hs : Squarefree (b^m+1)) (hd : d ∈ m.divisors) (he : e ∈ m.divisors) (hne : d≠e) :
    Nat.Coprime (fibre b d) (fibre b e) := by
  apply Nat.coprime_of_squarefree_mul
  apply Squarefree.squarefree_of_dvd _ hs
  rw [product_fibres hb hm, ← Finset.prod_pair (f := fibre b) hne]
  apply Finset.prod_dvd_prod_of_subset
  exact Finset.insert_subset hd (Finset.singleton_subset_iff.mpr he)

/-- Every prime in the seed has exactly one divisor label. -/
theorem unique_fibre {b m p : ℕ} (hb : 1<b) (hm : Odd m) (hs : Squarefree (b^m+1))
    (hp : p.Prime) (hdiv : p ∣ b^m+1) : ∃! d, d ∈ m.divisors ∧ p ∣ fibre b d := by
  rw [product_fibres hb hm] at hdiv
  obtain ⟨d,hd,pd⟩ := (hp.prime.dvd_finsetProd_iff (fibre b)).mp hdiv
  refine ⟨d,⟨hd,pd⟩,?_⟩
  rintro e ⟨he,pe⟩
  by_contra ne
  exact hp.not_dvd_one ((coprime_fibres hb hm hs he hd ne).gcd_eq_one ▸ Nat.dvd_gcd pe pd)

/-- Under squarefreeness every odd prime of a fibre has its exact order,
not only the representative supplied by `divisor_order_witness`. -/
theorem order_of_fibre_prime {b m d p : ℕ} (hb : 1<b) (hm : Odd m)
    (hs : Squarefree (b^m+1)) (hd : d ∈ m.divisors) (hp : p.Prime) (hp2 : p≠2)
    (hf : p ∣ fibre b d) : orderOf (b : ZMod p) = 2*d := by
  have : Fact p.Prime := ⟨hp⟩
  have dd := Nat.dvd_of_mem_divisors hd
  have od := Odd.of_dvd_nat hm dd
  have dp := Nat.pos_of_mem_divisors hd
  have pd : p ∣ b^d+1 := by
    rw [product_fibres hb od]
    exact hf.trans (Finset.dvd_prod_of_mem (fibre b) (Nat.mem_divisors.mpr ⟨dvd_refl _,dp.ne'⟩))
  have away : ¬p∣2*d := by
    intro bad
    rcases hp.dvd_mul.mp bad with h | ⟨k,h⟩
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · have kd : k∣d := by rw [h]; exact dvd_mul_left k p
      have ok := Odd.of_dvd_nat od kd
      have kp : 0<k := by by_contra! small; simp [Nat.eq_zero_of_le_zero small] at h; omega
      have less : k<d := by rw [h]; simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt kp
      have z := (ZMod.natCast_eq_zero_iff _ _).mpr pd
      push_cast at z
      rw [h,Nat.mul_comm p k,pow_mul,ZMod.pow_card] at z
      have pk : p ∣ b^k+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact z)
      rw [product_fibres hb ok] at pk
      obtain ⟨e,he,pe⟩ := (hp.prime.dvd_finsetProd_iff (fibre b)).mp pk
      have em : e ∈ m.divisors := Nat.mem_divisors.mpr
        ⟨(Nat.dvd_of_mem_divisors he).trans (kd.trans dd),(Nat.mem_divisors.mp hd).2⟩
      have ne : e≠d := (lt_of_le_of_lt (Nat.divisor_le he) less).ne
      exact hp.not_dvd_one ((coprime_fibres hb hm hs em hd ne).gcd_eq_one ▸ Nat.dvd_gcd pe hf)
  have : NeZero ((2*d:ℕ):ZMod p) := ⟨fun h => away ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  let f := (cyclotomic (2*d) ℤ).eval (b:ℤ)
  have pi : (p:ℤ) ∣ f := Int.natAbs_dvd_natAbs.mp (by simpa [fibre, f] using hf)
  have root : (cyclotomic (2*d) (ZMod p)).IsRoot (b:ZMod p) := by
    change (cyclotomic (2*d) (ZMod p)).eval (b:ZMod p)=0
    have changeRing := cyclotomic.eval_apply (b:ℤ) (2*d) (Int.castRingHom (ZMod p))
    simpa [f] using changeRing.trans (show (f:ZMod p)=0 from (ZMod.intCast_zmod_eq_zero_iff_dvd f p).mpr pi)
  exact (isRoot_cyclotomic_iff.mp root).eq_orderOf.symm

theorem dvd_fibre_iff_order {b m d p : ℕ} (hb : 1<b) (hm : Odd m)
    (hs : Squarefree (b^m+1)) (hd : d ∈ m.divisors) (hp : p.Prime) (hp2 : p≠2)
    (hseed : p ∣ b^m+1) : p ∣ fibre b d ↔ orderOf (b : ZMod p) = 2*d := by
  refine ⟨order_of_fibre_prime hb hm hs hd hp hp2,?_⟩
  intro h
  obtain ⟨e,⟨he,pe⟩,_⟩ := unique_fibre hb hm hs hp hseed
  have eqn := (order_of_fibre_prime hb hm hs he hp hp2 pe).symm.trans h
  have eq : e=d := by omega
  simpa [eq] using pe

#print axioms dvd_fibre_iff_order
#print axioms order_of_fibre_prime
#print axioms fibre_one
#print axioms one_lt_fibre
#print axioms product_fibres
#print axioms binary_seed
#print axioms coprime_fibres
#print axioms unique_fibre
end BinaryFibreFactorization
