import K19AnchorTransfer
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
/-! Extend the valuation-19 dyadic endpoint exclusion from 2^19 to 2^74.
The separation argument comes from the compact H1 endpoint proof. -/
namespace K19WideWindow
private theorem near_pow {t : ℕ} {z ε : ℚ} (_hε : 0≤ε) (small : ε≤1)
    (budget : (t:ℚ)*ε≤1/4) (lower : 1-ε≤z) (upper : z≤1+ε) :
    3/4≤z^t ∧ z^t≤4/3 := by
  have h0 : 0≤1-ε := by linarith
  have z0 := h0.trans lower
  have bern := one_add_mul_le_pow (a:=-ε) (by linarith : (-2:ℚ) ≤ -ε) t
  have bound : 3/4≤(1-ε)^t := by
    rw [sub_eq_add_neg]
    linarith only [bern,budget]
  have p : z*(1-ε)≤1 := (mul_le_mul_of_nonneg_right upper h0).trans (by nlinarith [sq_nonneg ε])
  have raised := pow_le_pow_left₀ (mul_nonneg z0 h0) p t
  rw [mul_pow,one_pow] at raised
  have zp := pow_nonneg z0 t
  exact ⟨bound.trans (pow_le_pow_left₀ h0 lower t),by
    nlinarith only [raised,mul_nonneg zp (sub_nonneg.mpr bound)]⟩

private theorem separated {A B d i : ℕ} {b ε : ℚ} (cop : B.Coprime A)
    (hd : 0<d) (size : d<B) (hb : 0<b) (hε : 0≤ε) (tiny : ε≤1) (small : (B:ℚ)*ε≤1/4)
    (cert : 1≤(b^B/(2:ℚ)^A)^d ∧ (b^B/(2:ℚ)^A)^d≤4/3) :
    ¬(1-ε ≤ b^d/(2:ℚ)^i ∧ b^d/(2:ℚ)^i ≤ 1+ε) := by
  intro near
  let y := b^d/(2:ℚ)^i
  let C := b^B/(2:ℚ)^A
  have yp := near_pow hε tiny small near.1 near.2
  change 3/4≤y^B ∧ y^B≤4/3 at yp
  change 1≤C^d ∧ C^d≤4/3 at cert
  have ident : y^B*(2:ℚ)^(i*B)=C^d*(2:ℚ)^(A*d) := by
    simp only [y,C,div_pow,←pow_mul,Nat.mul_comm d B]
    field_simp
  have distinct : A*d≠i*B := by
    intro eq
    have bd : B∣d := cop.dvd_of_dvd_mul_left (eq ▸ dvd_mul_left B i)
    exact (Nat.not_le_of_lt size) (Nat.le_of_dvd hd bd)
  rcases lt_or_gt_of_ne distinct with low|high
  · have gap := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show A*d+1≤i*B by omega)
    rw [pow_succ] at gap
    have a := mul_le_mul_of_nonneg_right yp.1 (by positivity : 0≤(2:ℚ)^(i*B))
    have bnd := mul_le_mul_of_nonneg_right cert.2 (by positivity : 0≤(2:ℚ)^(A*d))
    linarith only [a,bnd,gap,ident,pow_pos (by norm_num : (0:ℚ)<2) (A*d)]
  · have gap := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show i*B+1≤A*d by omega)
    rw [pow_succ] at gap
    have a := mul_le_mul_of_nonneg_right yp.2 (by positivity : 0≤(2:ℚ)^(i*B))
    have bnd := mul_le_mul_of_nonneg_right cert.1 (by positivity : 0≤(2:ℚ)^(A*d))
    linarith only [a,bnd,gap,ident,pow_pos (by norm_num : (0:ℚ)<2) (i*B)]


private theorem transfer {A B d : ℕ} (cop : B.Coprime A)
    (long : 18889465931478580854784<B) (small : (B:ℚ)*(1/2^80)≤1/4)
    (anchor : K19NatAnchors.Claim A B) (pos : 0<d) (max : d≤18889465931478580854784) :
    let R := (257:ℚ)^d/(2:ℚ)^(Nat.log2 (257^d))
    1+(1:ℚ)/2^80<R ∧ R<2-(1:ℚ)/2^80 := by
  let k := Nat.log2 (257^d)
  let R := (257:ℚ)^d/(2:ℚ)^k
  let ε := (1:ℚ)/2^80
  let C := (257:ℚ)^B/(2:ℚ)^A
  have denominator : 0<(2:ℚ)^A := by positivity
  have low : (2:ℚ)^A ≤ 257^B := by exact_mod_cast anchor.1
  have high : (75557863725914323419136:ℚ)*257^B ≤ 75557863725914323419137*2^A := by exact_mod_cast anchor.2
  have c1 : 1≤C := (one_le_div denominator).mpr low
  have cap : C≤1+(1:ℚ)/75557863725914323419136 := (div_le_iff₀ denominator).mpr (by linarith only [high])
  have dQ : (d:ℚ)≤18889465931478580854784 := by exact_mod_cast max
  have cpower := (near_pow (t:=d) (by norm_num : (0:ℚ)≤1/75557863725914323419136) (by norm_num)
    (by linarith only [dQ]) (by linarith only [c1] : 1-(1:ℚ)/75557863725914323419136≤C) cap).2
  have away (i : ℕ) := separated (i:=i) (b:=(257:ℚ)) (ε:=ε) cop
    pos (max.trans_lt long) (by norm_num) (by norm_num [ε]) (by norm_num [ε])
    small ⟨one_le_pow₀ c1,cpower⟩
  have bounds := (Nat.log2_eq_iff (pow_ne_zero d (by decide : (257:ℕ)≠0))).mp (rfl : Nat.log2 (257^d)=k)
  have kl : (2:ℚ)^k≤257^d := by exact_mod_cast bounds.1
  have kh : (257:ℚ)^d<2^(k+1) := by exact_mod_cast bounds.2
  have kp : 0<(2:ℚ)^k := by positivity
  have lR : 1≤R := (one_le_div kp).mpr kl
  have hR : R<2 := (div_lt_iff₀ kp).mpr (by simpa [pow_succ,mul_comm] using kh)
  have div2 : (257:ℚ)^d/2^(k+1)=R/2 := by simp only [R,pow_succ,div_div]
  have first := away k
  have last := away (k+1)
  change ¬(1-ε≤R ∧ R≤1+ε) at first
  rw [div2] at last
  have ep : 0<ε := by norm_num [ε]
  change 1+ε<R ∧ R<2-ε
  constructor
  · by_contra! h
    exact first ⟨by linarith only [lR,ep],h⟩
  · by_contra! h
    apply last
    constructor
    · apply (le_div_iff₀ (by norm_num : (0:ℚ)<2)).2
      linarith only [h,ep]
    · apply (div_le_iff₀ (by norm_num : (0:ℚ)<2)).2
      linarith only [hR,ep]

theorem interior {d : ℕ} (pos : 0<d) (max : d≤18889465931478580854784) :
    let R := (257:ℚ)^d/(2:ℚ)^(Nat.log2 (257^d))
    1+(1:ℚ)/2^80<R ∧ R<2-(1:ℚ)/2^80 :=
  transfer (A:=2339567354491264741570633) (B:=292240454210014903803228)
    (by decide) (by decide) (by norm_num) K19NatAnchors.wide pos max

#print axioms interior
end K19WideWindow
