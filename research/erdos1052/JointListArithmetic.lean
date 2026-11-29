import JointListKernel
import JointRoundedMass

/-! Exact integer comparisons for the bounded ordinary-prime search. -/
namespace JointListArithmetic
open Finset JointClosedCut JointListKernel
open JointSearch (euler cutUpper)

private theorem one_factor (p : ℕ) :
    ((if p=0 then 1 else p+1 : ℕ):ℚ) = mass p * ((max 1 p : ℕ):ℚ) := by
  cases p with
  | zero => norm_num [mass]
  | succ k =>
    have nn : 0<k+1 := Nat.succ_pos _
    have ne : ((k+1:ℕ):ℚ)≠0 := by exact_mod_cast nn.ne'
    rw [if_neg nn.ne',max_eq_right nn,mass,add_mul,one_mul,div_mul_cancel₀ _ ne]
    push_cast; ring

private theorem pair_spec (K : List ℕ) : 0<(productPair K).2 ∧
    ((productPair K).1:ℚ) = (K.map mass).prod*((productPair K).2:ℚ) := by
  induction K with
  | nil => simp [productPair]
  | cons p ps ih =>
    rcases eq : productPair ps with ⟨n,d⟩
    simp only [eq] at ih
    simp only [productPair,eq,List.map_cons,List.prod_cons,Nat.cast_mul]
    constructor
    · exact Nat.mul_pos (by omega) ih.1
    · rw [one_factor,ih.2]
      ring

theorem highHit_false {h : ℕ} {K : List ℕ} (nd : K.Nodup)
    (lt : euler K.toFinset < (h:ℚ)/(windowscale:ℚ)) : highHit h K=false := by
  rcases eq : productPair K with ⟨n,d⟩
  have pp := pair_spec K
  simp only [eq] at pp
  have wpos : (0:ℚ)<windowscale := by norm_num [windowscale]
  have dd : (0:ℚ)<d := by exact_mod_cast pp.1
  have lw := (lt_div_iff₀ wpos).mp lt
  have mass_eq : (K.map mass).prod=euler K.toFinset :=
    (List.prod_toFinset mass nd).symm
  have num : (n:ℚ)*(windowscale:ℚ)<(h:ℚ)*d := by
    calc
      _ = (euler K.toFinset * (windowscale:ℚ))*d := by rw [pp.2,mass_eq]; ring
      _ < _ := mul_lt_mul_of_pos_right lw dd
  have lt' : n*windowscale<h*d := by exact_mod_cast num
  simp [highHit,eq,Nat.not_le.mpr lt']

private theorem bump_mono {x y : ℕ} (le : x≤y) (a b : ℕ) :
    JointSearch.bump x a b ≤ JointSearch.bump y a b :=
  Nat.succ_le_succ (Nat.div_le_div_right (Nat.mul_le_mul_right a le))

private theorem bump_ge (x : ℕ) {a b : ℕ} (pos : 0<b) (h : b≤a) :
    x ≤ JointSearch.bump x a b :=
  (Nat.le_div_iff_mul_le pos).mpr (Nat.mul_le_mul_left x h) |>.trans (Nat.le_succ _)

private theorem rounded_sub {xs ys : List ℕ} (h : xs.Sublist ys) (T base : ℕ) (hT : 2≤T) :
    JointSearch.rounded T base xs ≤ JointSearch.rounded T base ys := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    exact ih.trans ((bump_ge _ (by omega : 0 < max 1 a) (Nat.le_succ _)).trans
      (bump_ge _ (by omega : 0<T-1) (by omega : T-1≤T+1)))
  | cons_cons a _ ih =>
    exact bump_mono (bump_mono ih (max 1 a+1) (max 1 a)) (T+1) (T-1)

private theorem same_round (T n : ℕ) (U : List Label) :
    JointSearch.rounded T n (U.map Label.value)=upperN T n U := by
  induction U with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons,JointSearch.rounded,upperN,ih]; rfl

theorem cutUpper_le_upperN (T n d : ℕ) (hT : 2≤T) (den : 0<d) (U : List Label) :
    cutUpper T ((n:ℚ)/d) (U.map Label.value).toFinset ≤
      (upperN T (bump scale n d) U : ℚ)/(scale:ℚ) := by
  let ps := U.map Label.value
  have eq : ps.dedup.toFinset=ps.toFinset := by ext p; simp
  have left := JointSearch.fast_list_bound T n d hT den ps.dedup (List.nodup_dedup _)
  rw [eq] at left
  have middle := rounded_sub ps.dedup_sublist T (bump scale n d) hT
  have upper : JointSearch.rounded T (bump scale n d) ps.dedup ≤ upperN T (bump scale n d) U :=
    middle.trans_eq (same_round _ _ U)
  apply left.trans
  exact div_le_div_of_nonneg_right (by exact_mod_cast upper) (by positivity)

#print axioms highHit_false
#print axioms cutUpper_le_upperN
end JointListArithmetic
