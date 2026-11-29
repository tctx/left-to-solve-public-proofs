import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace BinaryPathEstimate
open Finset
/-- A unary path whose successive shifts have dyadic multipliers stays
within one unit of its base when scaled by its cumulative dyadic exponent. -/
theorem path_bracket {X s n : ℕ} (xs : 1 < X) (sp : 0 < s)
    (v t b : ℕ → ℕ) (start : v 0+1=2^s*X) (index : t 0=s)
    (step : ∀ i,i+1<n → 0<b i ∧ v (i+1)+1=2^(b i)*v i ∧ t (i+1)=b i+t i)
    {i : ℕ} (hi : i<n) :
    2^(t i)*(X-1)+1 ≤ v i ∧ v i ≤ 2^(t i)*X := by
  induction i with
  | zero =>
    rw [index]
    have two : 2 ≤ 2^s := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) sp
    have eq : 2^s*(X-1)+2^s=2^s*X := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    omega
  | succ i ih =>
    obtain ⟨lo,up⟩ := ih (by omega)
    obtain ⟨bp,succ,idx⟩ := step i hi
    have two : 2 ≤ 2^(b i) := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) bp
    rw [idx,pow_add]
    constructor
    · have h := Nat.mul_le_mul_left (2^(b i)) lo
      rw [Nat.mul_add,Nat.mul_one] at h
      simpa only [Nat.mul_assoc] using
        (by omega : 2^(b i)*(2^(t i)*(X-1))+1 ≤ v (i+1))
    · have h := Nat.mul_le_mul_left (2^(b i)) up
      simpa only [Nat.mul_assoc] using
        (by omega : v (i+1) ≤ 2^(b i)*(2^(t i)*X))

/-- Per-vertex reciprocal inequalities add directly over all pre-merge
labels; the caller can choose the index type of its forest partition. -/
theorem sum_bracket {ι : Type*} (S : Finset ι) (v t : ι → ℕ) {X : ℕ} (xs : 1<X)
    (bracket : ∀ j∈S, 2^(t j)*(X-1)+1 ≤ v j ∧ v j ≤ 2^(t j)*X) :
    (∑j∈S,(1:ℚ)/2^(t j))/(X:ℚ) ≤ ∑j∈S,(1:ℚ)/(v j) ∧
    (∑j∈S,(1:ℚ)/(v j))*((X:ℚ)-1) ≤ ∑j∈S,(1:ℚ)/2^(t j) := by
  rw [Finset.sum_div,Finset.sum_mul]
  constructor
  · apply sum_le_sum
    intro j hj
    have h := bracket j hj
    have pos : 0 < (v j:ℚ) := by exact_mod_cast (show 0 < v j by omega)
    rw [div_div]
    apply one_div_le_one_div_of_le pos
    exact_mod_cast h.2
  · apply sum_le_sum
    intro j hj
    have h := (bracket j hj).1
    have pos : 0 < (v j:ℚ) := by exact_mod_cast (show 0 < v j by omega)
    have lo : (2:ℚ)^(t j)*((X:ℚ)-1) ≤ v j := by
      have casted : (2:ℚ)^(t j)*((X-1:ℕ):ℚ) ≤ v j := by exact_mod_cast (show 2^(t j)*(X-1) ≤ v j by omega)
      simpa [Nat.cast_sub (show 1≤X by omega)] using casted
    rw [one_div_mul_eq_div]
    apply (div_le_div_iff₀ pos (by positivity)).mpr
    linarith only [lo,mul_comm ((X:ℚ)-1) ((2:ℚ)^(t j)),one_mul (v j:ℚ)]

#print axioms path_bracket
#print axioms sum_bracket
end BinaryPathEstimate

namespace MergedPathEstimate
open Finset
private theorem tail (S : Finset ℕ) (lo : ∀ s∈S, 1≤s) :
    ∑ s∈S, (1/2:ℚ)^s ≤ 1 := by
  have sub : S ⊆ Ico 1 (S.sup id+1) := fun s hs =>
    mem_Ico.mpr ⟨lo s hs, Nat.lt_succ_of_le (Finset.le_sup (f:=id) hs)⟩
  calc
    _ ≤ ∑ s∈Ico 1 (S.sup id+1), (1/2:ℚ)^s :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ (1/2:ℚ)^1/(1-1/2) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = _ := by norm_num


/-- Two distinct ordinary children of a merge give a quadratic starting
size for every path rising from that merge. -/
theorem first_merge {X s leaf child other q : ℕ} (large : X < other)
    (seed : leaf+1=2^s*X) (sp : 0 < s) (xs : 1<X)
    (before : leaf ≤ child) (branch : 2*child*other ≤ q+1) :
    (2*X*(X-1))*2^s < q := by
  have pow2 : 2 ≤ 2^s := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) sp
  have rem : X-1+1=X := by omega
  have shift : 2^s*(X-1)+2^s=2^s*X := by rw [← Nat.mul_succ]; exact congrArg _ rem
  have lc : 2^s*(X-1)+1 ≤ child := by omega
  have t := Nat.mul_le_mul (Nat.mul_le_mul_left 2 lc) large.le
  nlinarith [t,branch]

/-- Covering the merged vertices by their upward paths may count a vertex
several times. The dyadic tail still gives a uniform reciprocal bound. -/
theorem merged_sum {P L : Finset ℕ} {n : ℕ → ℕ} {v : ℕ → ℕ → ℕ}
    {B : ℕ} (bp : 0<B) (lo : ∀ s∈L, 1≤s)
    (start : ∀ s∈L, 0<n s → B*2^s < v s 0)
    (growth : ∀ s∈L, ∀ i, i+1<n s → 2*v s i≤v s (i+1)+1)
    (cover : ∀ p∈P, ∃ s∈L, ∃ i<n s, v s i=p) :
    ∑ p∈P, 1/(p:ℚ) ≤ 2/(B:ℚ) := by
  have br : (0:ℚ)<B := by exact_mod_cast bp
  have floor' (s) (hs : s∈L) (i) (hi : i<n s) : (B*2^s)*2^i < v s i := by
    induction i with
    | zero => simpa using start s hs hi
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
      1/(v s i:ℚ) ≤ ((1/2:ℚ)^s/(B:ℚ))*(1/2)^i := by
    have b : ((B:ℚ)*(2:ℚ)^s)*2^i ≤ v s i := by exact_mod_cast (floor' s hs i hi).le
    calc
      _ ≤ 1/(((B:ℚ)*(2:ℚ)^s)*2^i) := one_div_le_one_div_of_le (by positivity) b
      _ = _ := by rw [div_pow,div_pow]; simp only [one_pow]; ring
  have row (s) (hs : s∈L) :
      ∑ i∈range (n s), 1/(v s i:ℚ) ≤ (2/(B:ℚ))*(1/2)^s := by
    calc
      _ ≤ ∑ i∈range (n s), ((1/2:ℚ)^s/(B:ℚ))*(1/2)^i :=
        sum_le_sum (fun i hi => atVertex s hs i (mem_range.mp hi))
      _ = ((1/2:ℚ)^s/(B:ℚ))*∑ i∈range (n s), (1/2:ℚ)^i := (mul_sum ..).symm
      _ ≤ ((1/2:ℚ)^s/(B:ℚ))*2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := geom_sum_Ico_le_of_lt_one (m:=0) (n:=n s) (x:=(1/2:ℚ)) (by norm_num) (by norm_num)
        rw [Nat.Ico_zero_eq_range] at h
        exact h.trans_eq (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ ∑ p∈Z.image g, 1/(p:ℚ) := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ ∑ t∈Z, 1/(g t:ℚ) := sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = ∑ s∈L, ∑ i∈range (n s), 1/(v s i:ℚ) := Finset.sum_sigma .. 
    _ ≤ ∑ s∈L, (2/(B:ℚ))*(1/2)^s := sum_le_sum row
    _ = (2/(B:ℚ))*∑ s∈L, (1/2:ℚ)^s := (mul_sum ..).symm
    _ ≤ (2/(B:ℚ))*1 := mul_le_mul_of_nonneg_left (tail L lo) (by positivity)
    _ = _ := by ring

#print axioms first_merge
#print axioms merged_sum
end MergedPathEstimate
namespace MergedPathEstimate
open Finset
/-- No bound on the length of an ancestor chain is needed. Finiteness of
the covered set supplies a common cutoff for the selected witnesses. -/
theorem iterate_sum {P L : Finset ℕ} (z parent : ℕ → ℕ) {B : ℕ}
    (bp : 0<B) (lo : ∀ s∈L, 1≤s) (start : ∀ s∈L,B*2^s < z s)
    (grow : ∀ r,2*(r-1) ≤ parent r-1)
    (cover : ∀ p∈P,∃ s∈L, ∃ i : ℕ, parent^[i] (z s)=p) :
    ∑ p∈P, 1/(p:ℚ) ≤ 2/(B:ℚ) := by
  classical
  choose label hlabel depth path using cover
  let level (p : ℕ) := if hp : p∈P then depth p hp else 0
  let cutoff := P.sup level + 1
  let v (s i : ℕ) := parent^[i] (z s)
  have positive (s) (hs : s∈L) (i) : 1<v s i := by
    induction i with
    | zero =>
      have hp : 0<B*2^s := Nat.mul_pos bp (Nat.two_pow_pos _)
      simpa [v] using (by have := start s hs; omega : 1<z s)
    | succ i ih =>
      change 1<parent^[i+1] (z s)
      rw [Function.iterate_succ_apply']
      have h := grow (v s i)
      change 1<parent (v s i)
      omega
  apply merged_sum (B:=B) (n:=fun _ => cutoff) (v:=v) bp lo
  · intro s hs _
    simpa [v] using start s hs
  · intro s hs i _
    have h := grow (v s i)
    have p := positive s hs i
    change 2*v s i ≤ parent^[i+1] (z s)+1
    rw [Function.iterate_succ_apply']
    change 2*v s i ≤ parent (v s i)+1
    omega
  · intro p hp
    have bound : level p ≤ P.sup level := Finset.le_sup (f:=level) hp
    have e : level p = depth p hp := by simp [level,hp]
    exact ⟨label p hp,hlabel p hp,depth p hp,by dsimp [cutoff]; omega,path p hp⟩
#print axioms iterate_sum
end MergedPathEstimate
