import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SquarefreeOddMobiusFibre
open Finset

/-- A finite subset of the dyadic tail from exponent three has mass at most 1/4. -/
private theorem tail (S : Finset ℕ) (lo : ∀ s∈S, 3≤s) :
    ∑ s∈S, (1/2:ℚ)^s ≤ 1/4 := by
  have sub : S ⊆ Ico 3 (S.sup id+1) := fun s hs =>
    mem_Ico.mpr ⟨lo s hs, Nat.lt_succ_of_le (Finset.le_sup (f:=id) hs)⟩
  calc
    _ ≤ ∑ s∈Ico 3 (S.sup id+1), (1/2:ℚ)^s :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ (1/2:ℚ)^3/(1-1/2) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = _ := by norm_num

/-- A union of leaf-to-root paths may overlap. Every vertex is counted on at
least one path, and each parent is at least twice its child minus one. -/
theorem reciprocal_budget {P L : Finset ℕ} {n : ℕ → ℕ} {v : ℕ → ℕ → ℕ}
    (leaf : ∀ s∈L, Odd s ∧ (v s 0).Prime ∧ v s 0+1=256*2^s)
    (growth : ∀ s∈L, ∀ i, i+1<n s → 2*v s i≤v s (i+1)+1)
    (cover : ∀ p∈P, ∃ s∈L, ∃ i<n s, v s i=p) :
    ∑ p∈P, 1/(p:ℚ) ≤ 1/510 := by
  have lo (s) (hs : s∈L) : 3≤s := by
    obtain ⟨⟨j,hj⟩,hp,hv⟩ := leaf s hs
    by_contra! h
    have h1 : s=1 := by omega
    have rhs : 256*2^s=512 := by rw [h1]; decide
    have eq : v s 0=511 := by omega
    have composite : ¬ Nat.Prime 511 := Nat.not_prime_mul (a:=7) (b:=73) (by decide) (by decide)
    exact composite (eq ▸ hp)
  have floor' (s) (hs : s∈L) (i) (hi : i<n s) : (255*2^s)*2^i < v s i := by
    induction i with
    | zero =>
      have start := (leaf s hs).2.2
      have pow : 2≤2^s := by
        calc
          2 = 2^1 := by decide
          _ ≤ _ := Nat.pow_le_pow_right (by decide) (by have := lo s hs; omega)
      simp only [pow_zero,mul_one]
      omega
    | succ i ih =>
      have prev := ih (by omega)
      have next := growth s hs i hi
      rw [pow_succ,←mul_assoc]
      omega
  let Z := L.sigma (fun s => range (n s))
  let g := fun t : Sigma (fun _ : ℕ => ℕ) => v t.1 t.2
  have sub : P ⊆ Z.image g := by
    intro p hp
    obtain ⟨s,hs,i,hi,eq⟩ := cover p hp
    exact mem_image.mpr ⟨⟨s,i⟩,Finset.mem_sigma.mpr ⟨hs,mem_range.mpr hi⟩,eq⟩
  have atVertex (s) (hs : s∈L) (i) (hi : i<n s) :
      1/(v s i:ℚ) ≤ ((1/2:ℚ)^s/255)*(1/2)^i := by
    have b : (255*(2:ℚ)^s)*2^i ≤ v s i := by exact_mod_cast (floor' s hs i hi).le
    calc
      _ ≤ 1/((255*(2:ℚ)^s)*2^i) := one_div_le_one_div_of_le (by positivity) b
      _ = _ := by rw [div_pow,div_pow]; simp only [one_pow]; ring
  have row (s) (hs : s∈L) :
      ∑ i∈range (n s), 1/(v s i:ℚ) ≤ (2/255:ℚ)*(1/2)^s := by
    calc
      _ ≤ ∑ i∈range (n s), ((1/2:ℚ)^s/255)*(1/2)^i :=
        sum_le_sum (fun i hi => atVertex s hs i (mem_range.mp hi))
      _ = ((1/2:ℚ)^s/255)*∑ i∈range (n s), (1/2:ℚ)^i := (mul_sum ..).symm
      _ ≤ ((1/2:ℚ)^s/255)*2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := geom_sum_Ico_le_of_lt_one (m:=0) (n:=n s) (x:=(1/2:ℚ)) (by norm_num) (by norm_num)
        rw [Nat.Ico_zero_eq_range] at h
        exact h.trans_eq (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ ∑ p∈Z.image g, 1/(p:ℚ) := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ ∑ t∈Z, 1/(g t:ℚ) := sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = ∑ s∈L, ∑ i∈range (n s), 1/(v s i:ℚ) := Finset.sum_sigma .. 
    _ ≤ ∑ s∈L, (2/255:ℚ)*(1/2)^s := sum_le_sum row
    _ = (2/255:ℚ)*∑ s∈L, (1/2:ℚ)^s := (mul_sum ..).symm
    _ ≤ (2/255:ℚ)*(1/4) := mul_le_mul_of_nonneg_left (tail L lo) (by norm_num)
    _ = _ := by norm_num

private theorem euler_bound (P : Finset ℕ) (f : ℕ → ℚ) (nn : ∀ p, 0≤f p) :
    (∏ p∈P,(1+f p))*(1-∑ p∈P,f p) ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [prod_insert hp,sum_insert hp]
    have a : 0≤∑ q∈P,f q := sum_nonneg fun q _ => nn q
    have b : 0≤∏ q∈P,(1+f q) := prod_nonneg (fun q _ => by linarith [nn q])
    have c := mul_nonneg (nn p) (add_nonneg (nn p) a)
    calc
      _ = (∏ q∈P,(1+f q))*((1+f p)*(1-(f p+∑ q∈P,f q))) := by ring
      _ ≤ (∏ q∈P,(1+f q))*(1-∑ q∈P,f q) :=
        mul_le_mul_of_nonneg_left (by nlinarith) b
      _ ≤ _ := ih

/-- At X=256 the lower Möbius estimate is incompatible with an unmarked
forest. Primality removes the first possible leaf, 511=7*73. -/
theorem impossible {P L : Finset ℕ} {n : ℕ → ℕ} {v : ℕ → ℕ → ℕ}
    (leaf : ∀ s∈L, Odd s ∧ (v s 0).Prime ∧ v s 0+1=256*2^s)
    (growth : ∀ s∈L, ∀ i, i+1<n s → 2*v s i≤v s (i+1)+1)
    (cover : ∀ p∈P, ∃ s∈L, ∃ i<n s, v s i=p)
    (cyclo : (1+1/256-3/256^5:ℚ) ≤ ∏ p∈P,(1+1/(p:ℚ))) : False := by
  have budget := reciprocal_budget leaf growth cover
  have up := euler_bound P (fun p => 1/(p:ℚ)) (fun _ => by positivity)
  have pos : 0 ≤ ∏ p∈P,(1+1/(p:ℚ)) := prod_nonneg fun _ _ => by positivity
  have h := mul_le_mul_of_nonneg_left (show (509/510:ℚ) ≤ 1-∑ p∈P,1/(p:ℚ) by linarith) pos
  exact (by norm_num : ¬ (1+1/256-3/256^5:ℚ)*(509/510) ≤ 1)
    (((mul_le_mul_of_nonneg_right cyclo (by norm_num : 0≤(509/510:ℚ))).trans h).trans up)

#print axioms reciprocal_budget
#print axioms impossible
end SquarefreeOddMobiusFibre

namespace SquarefreeOddMobiusFibre
open Finset Function
/-- At base 256 every leaf-to-root path exists without the large-prime
threshold used for the finite table at higher powers of 256. -/
theorem impossible_of_closed {T : Finset ℕ} (pr : ∀p∈T,p.Prime ∧ 256<p ∧ p%3=1)
    (cl : ∀q∈T, ∀r,r.Prime → r≠2 → r∣q+1 → r∈T)
    (unique : ∀r∈T, ∀p∈T, ∀q∈T,r∣p+1 → r∣q+1 → p=q)
    (lower : (1+1/256-3/256^5:ℚ) ≤ ∏p∈T,(1+1/(p:ℚ))) : False := by
  classical
  let leaf (p : ℕ) := p∈T ∧ ∀r∈T,¬r∣p+1
  let start (s : ℕ) := 256*2^s-1
  let parent (r : ℕ) := if h : ∃p∈T,r∣p+1 then h.choose else 2*r
  have owner {r p : ℕ} (hr : r∈T) (hp : p∈T) (d : r∣p+1) : parent r=p := by
    have ex : ∃q∈T,r∣q+1 := ⟨p,hp,d⟩
    simpa [parent,ex] using unique r hr ex.choose ex.choose_spec.1 p hp ex.choose_spec.2 d
  have step {r p : ℕ} (hr : r∈T) (hp : p∈T) (d : r∣p+1) : 2*r ≤ p+1 := by
    obtain ⟨k,eq⟩ := d
    have kr : 2≤k := by
      by_contra! small
      have rz := (pr r hr).2.2
      have pz := (pr p hp).2.2
      rcases (show k=0 ∨ k=1 by omega) with h|h <;> simp [h] at eq <;> omega
    have := Nat.mul_le_mul_left r kr
    omega
  have form {p : ℕ} (hp : leaf p) : ∃s,Odd s ∧ start s=p := by
    obtain ⟨b,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero p)
    have pure : u=1 := by
      by_contra no
      obtain ⟨r,rp,d⟩ := Nat.exists_prime_and_dvd no
      have dv : r∣p+1 := by
        rw [show p+1=2^b*u from eq]
        exact dvd_mul_of_dvd_right d _
      have ne : r≠2 := fun e => (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (e ▸ d))
      exact hp.2 r (cl p hp.1 r rp ne dv) dv
    rw [pure,mul_one] at eq
    have high := (pr p hp.1).2.1
    have bigger : 8<b := by
      by_contra! no
      have h := Nat.pow_le_pow_right (n:=2) (by decide) no
      norm_num at h
      omega
    have parity : Odd b := by
      by_contra h
      obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp h
      have pow : (2:ℕ)^b ≡ 1 [MOD 3] := by
        rw [hj,← two_mul,pow_mul]
        simpa using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow j
      change 2^b%3=1%3 at pow
      have := (pr p hp.1).2.2
      omega
    refine ⟨b-8,?_,?_⟩
    · obtain ⟨j,eq⟩ := parity
      exact ⟨j-4,by omega⟩
    · have decomp : 2^b=256*2^(b-8) := by
        conv_lhs => rw [show b=8+(b-8) by omega,pow_add]
        norm_num
      unfold start
      omega
  -- Beyond a root the path doubles. Only membership at the selected
  -- witness is needed; a longer artificial path preserves the upper bound.
  let up (r : ℕ) := if r∈T then parent r else 2*r
  have lifts (r : ℕ) : 2*r ≤ up r+1 := by
    by_cases hr : r∈T
    · by_cases supply : ∃p∈T,r∣p+1
      · simpa [up,hr,parent,supply] using step hr supply.choose_spec.1 supply.choose_spec.2
      · simp [up,hr,parent,supply]
    · simp [up,hr]
  -- For a path chosen by induction only true supplying steps are required.
  have actual (p : ℕ) (hp : p∈T) :
      ∃s,Odd s ∧ leaf (start s) ∧ ∃i : ℕ,up^[i] (start s)=p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases endp : ∀r∈T,¬r∣p+1
      · obtain ⟨t,ot,et⟩ := form (show leaf p from ⟨hp,endp⟩)
        exact ⟨t,ot,et ▸ ⟨hp,endp⟩,0,et⟩
      · push Not at endp
        obtain ⟨r,hr,d⟩ := endp
        have bound := step hr hp d
        have high := (pr r hr).2.1
        obtain ⟨t,ot,lf,j,reach⟩ := ih r (by omega) hr
        exact ⟨t,ot,lf,j+1,by rw [Function.iterate_succ_apply',reach]; simp [up,hr,owner hr hp d]⟩
  choose off offOdd starts ind reach using actual
  let offset (p : ℕ) := if hp : p∈T then off p hp else 0
  let depth (p : ℕ) := if hp : p∈T then ind p hp else 0
  apply impossible (L:=T.image offset) (n:=fun _ => T.sup depth+1)
    (v:=fun s i => up^[i] (start s)) _ _ _ lower
  · intro t h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    have ep : offset p=off p hp := by simp [offset,hp]
    rw [ep]
    have positive : 0<256*2^(off p hp) := by positivity
    exact ⟨offOdd p hp,(pr _ (starts p hp).1).1,by simp [start]; omega⟩
  · intro t ht i _
    rw [Function.iterate_succ_apply']
    exact lifts _
  · intro p hp
    have bound := Finset.le_sup (f:=depth) hp
    have ed : depth p=ind p hp := by simp [depth,hp]
    exact ⟨offset p,mem_image_of_mem _ hp,ind p hp,by omega,by simpa [offset,hp] using reach p hp⟩
#print axioms impossible_of_closed
end SquarefreeOddMobiusFibre
