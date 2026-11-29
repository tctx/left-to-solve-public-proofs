import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open Finset

-- In the first row the three smallest candidates are all composite.
theorem sharp_257_leaf_bound (L : Finset ℕ) (β : ℕ → ℚ)
    (hp : ∀ q∈L, q.Prime)
    (form : ∀ q∈L, ∃ k j : ℕ, 1 ≤ k ∧ 1 ≤ j ∧ q+1=2^k*257^j)
    (weights : ∀ q∈L, 0 ≤ β q ∧ β q ≤ ((q:ℚ)+1)/((q:ℚ)-1)) :
    ∏ q∈L, β q ≤ (2056/2054)*(66049/66046) := by
  classical
  let W := fun q : ℕ => ((q:ℚ)+1)/((q:ℚ)-1)
  let row := fun q : ℕ => ∃ k : ℕ, 1 ≤ k ∧ q+1=2^k*257
  let S := L.filter row
  let T := L.filter (fun q => ¬ row q)
  have s := fiber_bound (u:=2056) (by decide) S (by
    intro q hq
    obtain ⟨hqL,k,hk,eq⟩ := mem_filter.mp hq
    have pr := hp q hqL
    have four : 4 ≤ k := by
      by_contra! h
      have cases : k=1 ∨ k=2 ∨ k=3 := by omega
      rcases cases with rfl|rfl|rfl
      · have : q=513 := by omega
        subst q; norm_num at pr
      · have : q=1027 := by omega
        subst q; norm_num at pr
      · have : q=2055 := by omega
        subst q; norm_num at pr
    refine ⟨k-3,by omega,?_⟩
    rw [show (2056:ℕ)=2^3*257 by decide,←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel (by omega),eq])
  have t := zleaf_bound (z:=257) (by decide) 2 (by decide) T (by
    intro q hq
    obtain ⟨hqL,hn⟩ := mem_filter.mp hq
    obtain ⟨k,j,hk,hj,eq⟩ := form q hqL
    refine ⟨k,j,hk,?_,eq⟩
    by_contra! h
    have jeq : j=1 := by omega
    exact hn ⟨k,hk,by simpa [jeq] using eq⟩)
  have lift : ∏ q∈L, β q ≤ ∏ q∈L,W q :=
    prod_le_prod (fun q hq => (weights q hq).1) (fun q hq => (weights q hq).2)
  rw [←prod_filter_mul_prod_filter_not L row W] at lift
  apply lift.trans
  have nn : 0 ≤ ∏ q∈T,W q := prod_nonneg fun q hq =>
    le_trans (weights q (mem_filter.mp hq).1).1 (weights q (mem_filter.mp hq).1).2
  have both := mul_le_mul s t nn (by norm_num)
  exact both.trans (by norm_num)


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2
theorem donor_below_151 {a e : ℕ} {P : Finset ℕ} (ha : 17 ≤ a) (he : 2 ≤ e)
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+257^e)*(∏ p∈P,(p+1))=2^(a+1)*257^e*(∏ p∈P,p))
    (three : ∀ p∈P, 3∣p+1 → p=5) :
    ∃ p∈P, p<151 ∧ (5∣p+1 ∨ 7∣p+1) := by
  by_contra! neg
  have far {p : ℕ} (hp : p∈P) (hd : 5∣p+1 ∨ 7∣p+1) : 151≤p := by
    by_contra! h
    have := neg p hp h
    tauto
  let b5 : ℚ := (6/5)*(152/150)
  let b3 : ℚ := (4/3)*b5
  let b7 : ℚ := (8/7)*(152/150)
  let b61 : ℚ := (62/61)*(488/486)
  let b31 : ℚ := (32/31)*b61
  let b127 : ℚ := (128/127)*(1778/1776)
  let w (q : ℕ) : ℚ :=
    if q=3 then b3 else if q=5 then b5 else if q=7 then b7 else
    if q=31 then b31 else if q=61 then b61 else if q=127 then b127 else
    ((q:ℚ)+1)/((q:ℚ)-1)
  let D : Finset ℕ := {3,5,7,31,61,127}
  have ordinary (p : ℕ) (h : p∉D) : w p=((p:ℚ)+1)/((p:ℚ)-1) := by
    simp only [D,mem_insert,mem_singleton,not_or] at h
    simp [w,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2]
  have bounds (p : ℕ) (hp : p∈P) : 1+1/(p:ℚ) ≤ w p ∧ w p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases hs : p∈D
    · simp only [D,mem_insert,mem_singleton] at hs
      rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [w,b3,b5,b7,b31,b61,b127]
    · rw [ordinary _ hs]
      exact ⟨one_add_le_B (prime p hp).1.two_le, le_rfl⟩
  have zprime : Nat.Prime 257 := by norm_num
  obtain ⟨L,sub,term,ineq⟩ := master_gen (m:=a) (K:=257^e) (K':=1+257^e) (N:={257}) prime (prime_dvd_prime_pow zprime)
    (pow_pos (by decide) e) bal w bounds (by
      intro p hp c hc hd least special
      have hmem : c∈D := by by_contra skip; exact special (ordinary c skip)
      have away {r : ℕ} (pr : r.Prime) (r2 : r≠2) (rz : r≠257) (lt : r<c) :
          ¬r∣p+1 := fun dv => (Nat.not_le_of_lt lt) (least r pr r2 (by simpa using rz) dv)
      have h3 (lt : 3<c) := away Nat.prime_three (by decide) (by decide) lt
      have h5 (lt : 5<c) := away Nat.prime_five (by decide) (by decide) lt
      have cap := (bounds p hp).2
      have pr := (prime p hp).1
      simp only [D,mem_insert,mem_singleton] at hmem
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl
      · obtain rfl := three p hp hd
        norm_num [w,b3,b5]
      · exact far_step (N:=151) (by decide) (far hp (Or.inl hd)) cap (by norm_num [w,b5])
      · exact far_step (N:=151) (by decide) (far hp (Or.inr hd)) cap (by norm_num [w,b7])
      · rcases nx31_no35 pr hd (h3 (by decide)) (h5 (by decide)) with rfl|big
        · norm_num [w,b31,b61]
        · exact far_step (N:=433) (by decide) big cap (by norm_num [w,b31,b61])
      · exact far_step (N:=487) (by decide) (nx61_no35 pr hd (h3 (by decide)) (h5 (by decide)))
          cap (by norm_num [w,b61])
      · exact far_step (N:=1777) (by decide) (nx127_no35 pr hd (h3 (by decide)) (h5 (by decide)))
          cap (by norm_num [w,b127]))
  have leaf (q : ℕ) (hq : q∈L) (r : ℕ) (pr : r.Prime) (odd : r≠2) (dv : r∣q+1) : r=257 :=
    mem_singleton.mp (term q hq r pr odd dv)
  have pos (q : ℕ) (hq : q∈L) : 0<w q := lt_of_lt_of_le (by positivity) (bounds q (sub hq)).1
  let S := L.filter (fun q => 257∣q+1)
  let T := L.filter (fun q => ¬257∣q+1)
  have one := mersenne_bound w T (fun q hq => (prime q (sub (mem_filter.mp hq).1)).1)
    (fun q hq => two_pow_of_no_odd_prime (fun r pr odd dv =>
      (mem_filter.mp hq).2 ((leaf q (mem_filter.mp hq).1 r pr odd dv) ▸ dv)))
    (fun q hq => ⟨pos q (mem_filter.mp hq).1,(bounds q (sub (mem_filter.mp hq).1)).2⟩)
    (by norm_num [w,b3,b5,b7,b31,b61,b127])
  have two := sharp_257_leaf_bound S w (fun q hq => (prime q (sub (mem_filter.mp hq).1)).1)
    (zleaf_form zprime (by decide) prime sub leaf)
    (fun q hq => ⟨(pos q (mem_filter.mp hq).1).le,(bounds q (sub (mem_filter.mp hq).1)).2⟩)
  have nn : 0 ≤ ∏ q∈T,w q := prod_nonneg fun q hq => (pos q (mem_filter.mp hq).1).le
  have total := mul_le_mul two one nn (by norm_num)
  rw [prod_filter_mul_prod_filter_not L (fun q => 257∣q+1) w] at total
  have ratio : (((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤ 1+1/(257:ℚ)^2 := by
    push_cast
    calc
      _ = 1 + 1/(257:ℚ)^e := by field_simp; ring
      _ ≤ _ := by gcongr <;> norm_num
  have nnL := prod_nonneg (s:=L) (f:=w) fun q hq => (pos q hq).le
  have final := ineq.trans (mul_le_mul (mul_le_mul_of_nonneg_left ratio (by positivity)) total nnL (by positivity))
  exact close_17 ha final (by norm_num) (by norm_num [w,b3,b5,b7,b31,b61,b127])
    (by norm_num [w,b3,b5,b7,b31,b61,b127])
#print axioms donor_below_151

theorem small_donor_list {z n p : ℕ} (hz : z=17 ∨ z=257)
    (pr : p.Prime) (dv : p∣n) (lt : p<151) (donor : 5∣p+1 ∨ 7∣p+1)
    (shift : p+1∣2*n) (seven : ¬49∣n)
    (bad : ∀ r : ℕ, r.Prime → r≠2 → r≠5 → r≠z → r%3=2 → ¬r∣n) :
    p=13 ∨ p=19 ∨ p=79 ∨ p=139 := by
  have candidates : ∀ q : Fin 151, q.val.Prime → (5∣q.val+1 ∨ 7∣q.val+1) →
      q.val%3=2 ∨ q.val=13 ∨ q.val=19 ∨ q.val=79 ∨ q.val=97 ∨ q.val=109 ∨ q.val=139 := by
    decide +kernel
  rcases candidates ⟨p,lt⟩ pr donor with rem|h13|h19|h79|rfl|rfl|h139
  · exact False.elim (bad p pr (by omega) (by omega) (by rcases hz with rfl|rfl <;> omega) rem dv)
  · exact Or.inl h13
  · exact Or.inr (Or.inl h19)
  · exact Or.inr (Or.inr (Or.inl h79))
  · exact False.elim (seven ((show Nat.Coprime 49 2 by decide).dvd_of_dvd_mul_left
      ((show 49∣(97+1:ℕ) by decide).trans shift)))
  · have hit : 11∣n := (show Nat.Coprime 11 2 by decide).dvd_of_dvd_mul_left
      ((show 11∣(109+1:ℕ) by decide).trans shift)
    exact False.elim (bad 11 (by decide) (by decide) (by decide) (by omega) (by decide) hit)
  · exact Or.inr (Or.inr (Or.inr h139))

#print axioms small_donor_list

theorem four_small_donors {n a e : ℕ} {P : Finset ℕ} (ha : 17 ≤ a) (he : 2 ≤ e)
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+257^e)*(∏ p∈P,(p+1))=2^(a+1)*257^e*(∏ p∈P,p))
    (three : ∀ p∈P, 3∣p+1 → p=5) (div : ∀ p∈P,p∣n)
    (shift : ∀ p∈P,p+1∣2*n) (seven : ¬49∣n)
    (ban : ∀ r : ℕ, r.Prime → r≠2 → r≠5 → r≠257 → r%3=2 → ¬r∣n) :
    13∈P ∨ 19∈P ∨ 79∈P ∨ 139∈P := by
  obtain ⟨p,hp,small,d⟩ := donor_below_151 ha he prime bal three
  rcases small_donor_list (z:=257) (Or.inr rfl) (prime p hp).1 (div p hp) small d
    (shift p hp) seven ban with rfl|rfl|rfl|rfl <;> tauto

#print axioms four_small_donors
