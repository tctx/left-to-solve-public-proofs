import K19Middle8Semantic
namespace K19UnionArithmetic
open JointListKernel JointSearch Finset
open private JointSearch.upper_mono JointSearch.euler_mono from JointSearchEuler

def denominator : Nat := 2^80

def tooSmall (up : Nat) := decide (up*denominator≤(2*denominator-3)*JointListKernel.scale)

theorem reject_union {I : Input} {a e : ℕ} {P : Finset ℕ} {U : List Label}
    (low : 2-(3:ℚ)/denominator<euler P)
    (pr : ∀p∈P,p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (ht : 2≤I.cutoff) (den : 0<I.capD)
    (smooth : ∀{L : Finset ℕ}, (∀x∈L,I.cutoff<x) →
      (∀x∈L,∃k j:ℕ,1≤k ∧ x+1=2^k*257^j) → (∏x∈L,JointClosedCut.B x)≤(I.capN:ℚ)/I.capD)
    (covered : ∀p∈P,p≤I.cutoff → ∃l∈U,l.value=p) {up : Nat}
    (bound : upperN I.cutoff (JointListKernel.bump JointListKernel.scale I.capN I.capD) U≤up)
    (test : tooSmall up=true) : False := by
  have sub : P.filter (·≤I.cutoff) ⊆ (U.map Label.value).toFinset := by
    intro p h
    exact List.mem_toFinset.mpr (List.mem_map.mpr (covered p (mem_filter.mp h).1 (mem_filter.mp h).2))
  have cut := JointClosedCut.side_cut (F:=P) ht smooth pr bal (Subset.rfl) (fun _ _ _ h _=>h)
  have b := cut.trans ((JointSearch.upper_mono ht (by positivity) sub).trans
    (JointListArithmetic.cutUpper_le_upperN _ _ _ ht den U))
  have up' : euler P≤(up:ℚ)/JointListKernel.scale :=
    b.trans (div_le_div_of_nonneg_right (show (upperN I.cutoff (JointListKernel.bump JointListKernel.scale I.capN I.capD) U : ℚ) ≤ (up:ℚ) by exact_mod_cast bound) (by positivity))
  have ss : (0:ℚ)<JointListKernel.scale := by norm_num [JointListKernel.scale]
  have pos : (0:ℚ)<denominator := by norm_num [denominator]
  have numeric : up*denominator≤(2*denominator-3)*JointListKernel.scale := of_decide_eq_true test
  change up*denominator≤(2*denominator-3)*JointListKernel.scale at numeric
  have rhs : ((2*denominator-3 : ℕ):ℚ)=2*denominator-3 := by norm_num [denominator]
  have inequality : (up:ℚ)*denominator≤(2*denominator-3)*JointListKernel.scale := by
    rw [←rhs]
    exact_mod_cast numeric
  have prod := (le_div_iff₀ ss).mp up'
  have lt := (lt_div_iff₀ pos).mp (show 2-euler P<(3:ℚ)/denominator by linarith)
  nlinarith [mul_le_mul_of_nonneg_right prod pos.le,
    mul_lt_mul_of_pos_right lt ss]

theorem reject_required {P : Finset ℕ} {K : List Nat} (up : euler P<2)
    (nd : K.Nodup) (sub : K.toFinset⊆P) (hit : highHit (2*windowscale) K=true) : False := by
  have lt := (JointSearch.euler_mono sub).trans_lt up
  have z : ((2*windowscale : ℕ):ℚ)/windowscale=2 := by norm_num [windowscale]
  rw [←z] at lt
  rw [JointListArithmetic.highHit_false nd lt] at hit
  contradiction

#print axioms reject_union
#print axioms reject_required
end K19UnionArithmetic
