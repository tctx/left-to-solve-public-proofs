import Mathlib.Tactic

/-! Finite path refinements of the telescoping chain estimate in
S. W. Graham, Unitary Perfect Numbers with Squarefree Odd Part (1989), Lemma 2. -/
namespace ModFiveChainSaving

def unit (p : ℕ) : ℚ := ((p:ℚ)+1)/p
def ceiling (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
def saving (p : ℕ) : ℚ := 1-3/(4*(p:ℚ)-1)
def next (p : ℕ) : ℕ := 2*p-1
def along : ℕ → ℕ → ℕ
  | 0,p => p
  | k+1,p => along k (next p)

/-- Product of the unitary factors along a finite chain of simple primes.
A successor q pays the preceding prime p through p dividing q+1. -/
inductive Path : ℕ → ℚ → Prop
  | stop {p : ℕ} (pr : p.Prime) (large : 5<p) (rem : p%3=1) : Path p (unit p)
  | link {p q : ℕ} {v : ℚ} (pr : p.Prime) (large : 5<p) (rem : p%3=1)
      (div : p∣q+1) (tail : Path q v) : Path p (unit p*v)

private theorem data {p w} (path : Path p w) : p.Prime ∧ 5<p ∧ p%3=1 := by
  cases path <;> exact ⟨by assumption,by assumption,by assumption⟩

private theorem mod_six {p : ℕ} (pr : p.Prime) (large : 5<p) (rem : p%3=1) :
    p%6=1 := by
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have tab : ∀ s : Fin 6,s.val%2=1 → s.val%3=1 → s.val=1 := by decide
  exact tab ⟨p%6,Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd _ (by decide : 2∣6)).trans odd)
    ((Nat.mod_mod_of_dvd _ (by decide : 3∣6)).trans rem)

private theorem next_or_gap {p q : ℕ} (pm : p%6=1) (qm : q%6=1) (d : p∣q+1) :
    q=next p ∨ 8*p-1≤q := by
  obtain ⟨k,hk⟩ := d
  have e : (q+1)%6=2 := by rw [Nat.add_mod,qm]
  rw [hk,Nat.mul_mod,pm,one_mul,Nat.mod_mod] at e
  by_cases h : k=2
  · left
    subst k
    unfold next
    omega
  · right
    have lb : 8≤k := by omega
    have cmp := Nat.mul_le_mul_left p lb
    omega

private theorem unit_nonneg (p : ℕ) : 0≤unit p := by unfold unit; positivity

private theorem ceiling_one {p : ℕ} (h : 2≤p) : 1≤ceiling p := by
  have hp : (2:ℚ)≤p := by exact_mod_cast h
  exact (le_div_iff₀ (by linarith : 0<(p:ℚ)-1)).mpr (by linarith)

private theorem anti {p q : ℕ} (h : 2≤p) (le : p≤q) : ceiling q≤ceiling p := by
  have p0 : (2:ℚ)≤p := by exact_mod_cast h
  have pq : (p:ℚ)≤q := by exact_mod_cast le
  unfold ceiling
  exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)

private theorem saving_mono {p q : ℕ} (h : 2≤p) (le : p≤q) : saving p≤saving q := by
  have p0 : (2:ℚ)≤p := by exact_mod_cast h
  have pq : (p:ℚ)≤q := by exact_mod_cast le
  have v : 3/(4*(q:ℚ)-1) ≤ 3/(4*(p:ℚ)-1) :=
    (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
  unfold saving
  linarith

private theorem full {p : ℕ} (h : 2≤p) : unit p*ceiling (next p)=ceiling p := by
  have hp : (2:ℚ)≤p := by exact_mod_cast h
  have cast : (next p:ℚ)=2*p-1 := by
    unfold next
    rw [Nat.cast_sub (by omega : 1≤2*p)]
    push_cast
    rfl
  unfold unit ceiling
  rw [cast]
  rw [div_mul_div_comm,div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (by linarith)]
  ring

private theorem gap {p : ℕ} (h : 2≤p) : unit p*ceiling (8*p-1)=ceiling p*saving p := by
  have hp : (2:ℚ)≤p := by exact_mod_cast h
  have cast : ((8*p-1:ℕ):ℚ)=8*p-1 := by
    rw [Nat.cast_sub (by omega : 1≤8*p)]
    push_cast
    rfl
  unfold unit ceiling saving
  rw [cast]
  have den : 4*(p:ℚ)-1≠0 := by linarith
  have save : 1-3/(4*(p:ℚ)-1)=(4*p-4)/(4*p-1) := by
    apply (eq_div_iff den).mpr
    rw [sub_mul,one_mul,div_mul_cancel₀ _ den]
    ring
  rw [save,div_mul_div_comm,div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (mul_ne_zero (by linarith) den)]
  ring

theorem path_ceiling {p w} (path : Path p w) : w≤ceiling p := by
  induction path with
  | @stop p pr large rem =>
    have h := mul_le_mul_of_nonneg_left (ceiling_one (p:=next p) (by unfold next; omega)) (unit_nonneg p)
    simpa only [mul_one,full (by omega : 2≤p)] using h
  | @link p q v pr large rem div tail ih =>
    obtain ⟨qp,ql,qr⟩ := data tail
    have step : next p≤q := (next_or_gap (mod_six pr large rem) (mod_six qp ql qr) div).elim
      (fun h => h.ge) (fun h => by unfold next; omega)
    rw [←full (by omega : 2≤p)]
    exact mul_le_mul_of_nonneg_left (ih.trans (anti (by unfold next; omega) step)) (unit_nonneg p)

private theorem along_ge {p : ℕ} (hp : 1≤p) (k : ℕ) : p≤along k p := by
  induction k generalizing p with
  | zero => exact le_rfl
  | succ k ih =>
    have h : p≤next p := by unfold next; omega
    exact h.trans (ih (hp.trans h))

/-- A composite candidate anywhere on the doubling chain gives a quantified
saving, uniform over the actual subsequent length and all possible branches. -/
theorem path_composite_saving (k : ℕ) {p w} (path : Path p w)
    (bad : ¬(along (k+1) p).Prime) : w≤ceiling p*saving (along k p) := by
  induction k generalizing p w with
  | zero =>
    obtain ⟨pr,large,rem⟩ := data path
    cases path with
    | stop =>
      have h := mul_le_mul_of_nonneg_left (ceiling_one (p:=8*p-1) (by omega)) (unit_nonneg p)
      simpa only [mul_one,gap (by omega : 2≤p),along] using h
    | link _ _ _ div tail =>
      obtain ⟨qp,ql,qr⟩ := data tail
      rcases next_or_gap (mod_six pr large rem) (mod_six qp ql qr) div with eq|skip
      · change ¬(next p).Prime at bad
        exact (bad (eq ▸ qp)).elim
      · exact (mul_le_mul_of_nonneg_left
          ((path_ceiling tail).trans (anti (by omega) skip)) (unit_nonneg p)).trans_eq (gap (by omega))
  | succ k ih =>
    obtain ⟨pr,large,rem⟩ := data path
    have up : p≤along (k+1) p := along_ge (by omega) _
    have mon := mul_le_mul_of_nonneg_left (saving_mono (by omega : 2≤p) up)
      (zero_le_one.trans (ceiling_one (by omega : 2≤p)))
    cases path with
    | stop =>
      have h := mul_le_mul_of_nonneg_left (ceiling_one (p:=8*p-1) (by omega)) (unit_nonneg p)
      simp only [mul_one,gap (by omega : 2≤p)] at h
      exact h.trans mon
    | @link _ q v _ _ _ div tail =>
      obtain ⟨qp,ql,qr⟩ := data tail
      rcases next_or_gap (mod_six pr large rem) (mod_six qp ql qr) div with eq|skip
      · subst q
        have nextBound := ih tail bad
        calc
          _ ≤ unit p*(ceiling (next p)*saving (along k (next p))) :=
            mul_le_mul_of_nonneg_left nextBound (unit_nonneg p)
          _ = _ := by rw [←mul_assoc,full (by omega : 2≤p)]; rfl
      · have h := (mul_le_mul_of_nonneg_left
          ((path_ceiling tail).trans (anti (by omega) skip)) (unit_nonneg p)).trans_eq (gap (by omega))
        exact h.trans mon

private theorem prime_mod5_ne_zero {q : ℕ} (qp : q.Prime) (qh : 5<q) : q%5≠0 := by
  intro h
  have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) qp).mp
    (Nat.dvd_of_mod_eq_zero h)
  omega

/-- Except in the residue class 1 modulo 5, pure doubling must break by its
third step. The multiplier 1-3/(16p-13) is strictly below one. -/
theorem path_mod_five_saving {p w} (path : Path p w) (res : p%5≠1) :
    w≤ceiling p*(1-3/(16*(p:ℚ)-13)) := by
  obtain ⟨pr,large,rem⟩ := data path
  have notzero := prime_mod5_ne_zero pr large
  have x1 : along 1 p=2*p-1 := rfl
  have x2 : along 2 p=4*p-3 := by simp only [along,next]; omega
  have size (x : ℕ) (hx : 5<x) : 5<next x := by unfold next; omega
  have move2 (x : ℕ) (hx : 5<x) (r : x%5=2) : next x%5=3 := by unfold next; omega
  have move4 (x : ℕ) (hx : 5<x) (r : x%5=4) : next x%5=2 := by unfold next; omega
  have stop3 (x : ℕ) (hx : 5<x) (r : x%5=3) : ¬(next x).Prime := by
    intro prime
    exact prime_mod5_ne_zero prime (size x hx) (by unfold next; omega)
  have hit : ¬(along 1 p).Prime ∨ ¬(along 2 p).Prime ∨ ¬(along 3 p).Prime := by
    have bound := Nat.mod_lt p (by decide : 0<5)
    rcases (show p%5=2 ∨ p%5=3 ∨ p%5=4 by omega) with r|r|r
    · exact Or.inr (Or.inl (stop3 _ (size p large) (move2 p large r)))
    · exact Or.inl (stop3 p large r)
    · exact Or.inr (Or.inr (stop3 _ (size _ (size p large))
        (move2 _ (size p large) (move4 p large r))))
  have sc : saving (along 2 p)=1-3/(16*(p:ℚ)-13) := by
    unfold saving
    rw [x2,Nat.cast_sub (by omega : 3≤4*p)]
    push_cast
    ring_nf
  rw [←sc]
  rcases hit with h|h|h
  · apply (path_composite_saving 0 path h).trans
    exact mul_le_mul_of_nonneg_left (saving_mono (by change 2≤p; omega)
      (along_ge (p:=p) (by omega) 2)) (zero_le_one.trans (ceiling_one (by omega)))
  · apply (path_composite_saving 1 path h).trans
    apply mul_le_mul_of_nonneg_left
    · apply saving_mono <;> rw [x1] <;> first | rw [x2]; omega | omega
    · exact zero_le_one.trans (ceiling_one (by omega))
  · exact path_composite_saving 2 path h

#print axioms path_mod_five_saving

/-- A weight satisfying the framework's one-step path comparison.
The correction records the first forced multiple of five on a doubling path. -/
def budget (p : ℕ) : ℚ :=
  if p%5=3 then ceiling p*saving p else
  if p%5=2 then ceiling p*saving (next p) else
  if p%5=4 then ceiling p*saving (next (next p)) else ceiling p

private theorem save_le_one {p : ℕ} (hp : 2≤p) : saving p≤1 := by
  have hp' : (2:ℚ)≤p := by exact_mod_cast hp
  have : 0≤3/(4*(p:ℚ)-1) := div_nonneg (by norm_num) (by linarith)
  unfold saving
  linarith

theorem budget_comparison {p : ℕ} (hp : 5<p) :
    unit p ≤ budget p ∧ budget p ≤ ceiling p := by
  have h2 : 2≤p := by omega
  have cn := zero_le_one.trans (ceiling_one h2)
  have min : unit p≤ceiling p*saving p := by
    have b := mul_le_mul_of_nonneg_left (ceiling_one (p:=8*p-1) (by omega)) (unit_nonneg p)
    simpa only [mul_one,gap h2] using b
  have pair (x : ℕ) (le : p≤x) : unit p ≤ ceiling p*saving x ∧ ceiling p*saving x≤ceiling p := by
    refine ⟨min.trans (mul_le_mul_of_nonneg_left (saving_mono h2 le) cn),?_⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (save_le_one (h2.trans le)) cn
  have n1 : p≤next p := by unfold next; omega
  have n2 : p≤next (next p) := by unfold next; omega
  unfold budget
  split
  · exact pair p le_rfl
  split
  · exact pair _ n1
  split
  · exact pair _ n2
  · exact ⟨(pair p le_rfl).1.trans (pair p le_rfl).2,le_rfl⟩

theorem budget_step {p q : ℕ} (lp : 5<p) (lq : 5<q) (pp : p.Prime) (qp : q.Prime)
    (pr : p%3=1) (qr : q%3=1) (d : p∣q+1) :
    unit p*budget q ≤ budget p := by
  have h2 : 2≤p := by omega
  have ub := (budget_comparison lq).2
  have cn := zero_le_one.trans (ceiling_one h2)
  have cover : ceiling p*saving p≤budget p := by
    unfold budget
    split
    · exact le_rfl
    split
    · exact mul_le_mul_of_nonneg_left (saving_mono h2 (by unfold next; omega)) cn
    split
    · exact mul_le_mul_of_nonneg_left (saving_mono h2 (by unfold next; omega)) cn
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (save_le_one h2) cn
  rcases next_or_gap (mod_six pp lp pr) (mod_six qp lq qr) d with eq|big
  · subst q
    have upper := prime_mod5_ne_zero qp lq
    have lower := prime_mod5_ne_zero pp lp
    have bound := Nat.mod_lt p (by decide : 0<5)
    by_cases one : p%5=1
    · have lhs := mul_le_mul_of_nonneg_left ub (unit_nonneg p)
      simpa only [full h2,budget,one,show (1:ℕ)≠3 by decide,show (1:ℕ)≠2 by decide,show (1:ℕ)≠4 by decide,if_false] using lhs
    by_cases two : p%5=2
    · have three : next p%5=3 := by unfold next; omega
      simp only [budget,two,three,show (2:ℕ)≠3 by decide,if_true,if_false]
      rw [←mul_assoc,full h2]
    by_cases three : p%5=3
    · exfalso
      apply upper
      unfold next
      omega
    · have four : p%5=4 := by omega
      have two' : next p%5=2 := by unfold next; omega
      simp only [budget,four,two',show (4:ℕ)≠3 by decide,show (4:ℕ)≠2 by decide,show (2:ℕ)≠3 by decide,if_true,if_false]
      rw [←mul_assoc,full h2]
  · have h := mul_le_mul_of_nonneg_left (ub.trans (anti (by omega) big)) (unit_nonneg p)
    exact h.trans ((gap h2).le.trans cover)

#print axioms budget_comparison
#print axioms budget_step


private theorem along_formula {p : ℕ} (hp : 1≤p) (k : ℕ) :
    along k p=2^k*(p-1)+1 := by
  induction k generalizing p with
  | zero => simp only [along,pow_zero,one_mul]; omega
  | succ k ih =>
    have large : 1≤next p := by unfold next; omega
    have pred : next p-1=2*(p-1) := by unfold next; omega
    rw [along,ih large,pred,pow_succ]
    ring

/-- Every Mersenne terminal p has a forced break: its bth doubling candidate
is exactly p², where 2^b=p+1. -/
theorem mersenne_terminal {p w b} (path : Path p w) (shift : p+1=2^b) :
    w≤ceiling p*saving (along (b-1) p) := by
  obtain ⟨pr,large,_⟩ := data path
  have pos : 1≤b := by
    by_contra! zero
    have : b=0 := by omega
    simp [this] at shift
    omega
  apply path_composite_saving (b-1) path
  rw [Nat.sub_add_cancel pos,along_formula (by omega),←shift]
  have square : (p+1)*(p-1)+1=p*p := by
    cases p with
    | zero => omega
    | succ p => simp only [Nat.succ_sub_one]; ring
  rw [square]
  exact Nat.not_prime_mul (by omega) (by omega)

/-- Every shifted multiple of 257 has a forced break: the fifteenth
doubling candidate is divisible by 257, since 2^16=1 modulo 257. -/
theorem terminal_257 {p w} (path : Path p w) (shift : 257∣p+1) :
    w≤ceiling p*saving (along 14 p) := by
  obtain ⟨_,large,_⟩ := data path
  apply path_composite_saving 14 path
  rw [along_formula (by omega)]
  norm_num1
  obtain ⟨t,ht⟩ := shift
  have div : 257∣32768*(p-1)+1 := ⟨32768*t-255,by omega⟩
  intro claimed
  have eq := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) claimed).mp div
  omega

#print axioms mersenne_terminal
#print axioms terminal_257

end ModFiveChainSaving
