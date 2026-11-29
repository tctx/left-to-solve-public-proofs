import JointSearchEuler

/-! Fixed-point integer upper bounds avoid multiplying large rational
denominators for every possible supplier in a terminal search box. -/
namespace JointSearch
open JointClosedCut Finset

def scale : ℕ := 2^112
def bump (n a b : ℕ) : ℕ := n*a/b + 1

private theorem bump_le {n a b : ℕ} (pos : 0 < b) :
    (n:ℚ)*a/b ≤ (bump n a b : ℚ) := by
  apply (div_le_iff₀ (by exact_mod_cast pos : (0:ℚ) < b)).mpr
  have h := (Nat.lt_mul_div_succ (n*a) pos).le
  exact_mod_cast (show n*a ≤ bump n a b * b by simpa [bump,Nat.mul_comm b] using h)

def rounded (T base : ℕ) : List ℕ → ℕ
  | [] => base
  | p::ps => bump (bump (rounded T base ps) (max 1 p + 1) (max 1 p)) (T+1) (T-1)

private theorem rounded_bound {T : ℕ} (ht : 2≤T) (base : ℕ) (ps : List ℕ) :
    (base:ℚ)*(ps.map (fun p => mass p * B T)).prod ≤ (rounded T base ps : ℚ) := by
  induction ps with
  | nil => simp [rounded]
  | cons p ps ih =>
    have hp : 0 < max 1 p := by omega
    have hT : 0 < T-1 := by omega
    have qT : 0 < (T:ℚ)-1 := by apply sub_pos.mpr; exact_mod_cast (show 1 < T by omega)
    have m0 : 0 ≤ mass p := by dsimp [mass]; positivity
    have b0 : 0 ≤ B T := div_nonneg (by positivity) qT.le
    have mBound : mass p ≤ (((max 1 p:ℕ):ℚ)+1)/(max 1 p:ℕ) := by
      cases p with
      | zero => norm_num [mass]
      | succ v =>
        have h : max 1 (v+1)=v+1 := max_eq_right (by omega)
        have po : (0:ℚ)<(v+1:ℕ) := by exact_mod_cast Nat.succ_pos v
        simpa only [mass,h,add_div,div_self po.ne'] using (le_refl (1+1/((v+1:ℕ):ℚ)))
    have h1 := bump_le (n:=rounded T base ps) (a:=max 1 p+1) hp
    have h2 := bump_le (n:=bump (rounded T base ps) (max 1 p+1) (max 1 p)) (a:=T+1) hT
    simp only [Nat.cast_add,Nat.cast_one] at h1 h2
    rw [Nat.cast_sub (by omega : 1≤T),Nat.cast_one] at h2
    simp only [rounded,List.map_cons,List.prod_cons]
    calc
      _ = ((base:ℚ)*(ps.map (fun p => mass p*B T)).prod)*mass p*B T := by ring
      _ ≤ (rounded T base ps : ℚ)*mass p*B T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ih m0) b0
      _ ≤ (rounded T base ps : ℚ)*((((max 1 p:ℕ):ℚ)+1)/(max 1 p:ℕ))*B T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mBound (by positivity)) b0
      _ ≤ (bump (rounded T base ps) (max 1 p+1) (max 1 p):ℚ)*B T := by
        apply mul_le_mul_of_nonneg_right _ b0
        simpa only [mul_div_assoc] using h1
      _ ≤ _ := by simpa only [B,mul_div_assoc] using h2

def fastUpper (T capNum capDen : ℕ) (U : Finset ℕ) : ℚ :=
  (rounded T (bump scale capNum capDen) (U.sort (·≤·)) : ℚ) / (scale:ℚ)

theorem fast_list_bound (T n d : ℕ) (hT : 2≤T) (den : 0<d) (ps : List ℕ) (nd : ps.Nodup) :
    cutUpper T ((n:ℚ)/d) ps.toFinset ≤ (rounded T (bump scale n d) ps : ℚ)/(scale:ℚ) := by
  classical
  have sc : (0:ℚ) < scale := by norm_num [scale]
  have eq : (ps.map (fun p => mass p*B T)).prod = euler ps.toFinset*(B T)^ps.toFinset.card := by
    have h := List.prod_toFinset (fun p => mass p*B T) nd
    simpa only [Finset.prod_mul_distrib,Finset.prod_const,euler] using h.symm
  have b0 : 0 ≤ B T := by
    apply div_nonneg (by positivity)
    have h : (1:ℚ) ≤ T := by exact_mod_cast (show 1≤T by omega)
    linarith
  have pos : 0 ≤ euler ps.toFinset*(B T)^ps.toFinset.card := by
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => by dsimp [JointClosedCut.mass]; positivity) (pow_nonneg b0 _)
  have init := bump_le (n:=scale) (a:=n) den
  have hh := mul_le_mul_of_nonneg_right init pos
  have rh := rounded_bound hT (bump scale n d) ps
  rw [eq] at rh
  change cutUpper T ((n:ℚ)/d) ps.toFinset ≤ (rounded T (bump scale n d) ps:ℚ)/(scale:ℚ)
  apply (le_div_iff₀ sc).mpr
  exact (show cutUpper T ((n:ℚ)/d) ps.toFinset * scale = (scale:ℚ)*n/d*(euler ps.toFinset*(B T)^ps.toFinset.card) by unfold cutUpper; ring).trans_le (hh.trans rh)

theorem fast_bound {T n d : ℕ} (hT : 2≤T) (den : 0 < d) (U : Finset ℕ) :
    cutUpper T ((n:ℚ)/d) U ≤ fastUpper T n d U := by
  simpa only [Finset.sort_toFinset,fastUpper] using
    (fast_list_bound T n d hT den (U.sort (·≤·)) (U.sort_nodup (·≤·)))

#print axioms fast_list_bound
#print axioms fast_bound
end JointSearch
