import KnownParentCut
namespace JointClosedCut
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
theorem prime_actual_cut {T : ℕ} {cap : ℚ} {P : Finset ℕ} (hT : 2≤T)
    (smooth : ∀{L : Finset ℕ}, (∀p∈L,p.Prime) → (∀ x∈L,T<x) →
      (∀ x∈L,∃ k j : ℕ,1≤k ∧ x+1=2^k*257^j) → (∏x∈L,B x)≤cap)
    (pr : ∀p∈P,p.Prime ∧ p≠2)
    (inside : ∀q:ℕ,q.Prime → q≠2 → q∉({257}:Finset ℕ) → ∀p∈P,q∣p+1→q∈P)
    (unique : ∀q:ℕ,q.Prime → q≠2 → q∉({257}:Finset ℕ) →
        ∀p∈P,∀r∈P,q∣p+1→q∣r+1→p=r) :
    let S := P.filter fun p=> p≤T
    let U := S.filter fun p=> ∀ q∈S,¬p∣q+1
    (∏ p∈P,mass p) ≤ (∏ p∈S,mass p)*(B T)^U.card*cap := by
  classical
  let S := P.filter fun p=>p≤T
  let U := S.filter fun p=>∀ q∈S,¬p∣q+1
  let A := P.filter fun p=>¬p≤T
  change _ ≤ (∏ p∈S,mass p)*(B T)^U.card*_
  have bone : 1≤B T := by
    have pos : (0:ℚ)<(T:ℚ)-1 := by
      apply sub_pos.mpr
      exact_mod_cast (show 1<T by omega)
    apply (le_div_iff₀ pos).mpr
    linarith
  obtain ⟨g,hg⟩ := exists_child ({257}:Finset ℕ)
  have full (p) (hp:p∈A) : p∈P := (mem_filter.mp hp).1
  have large (p) (hp:p∈A) : T<p := by have := (mem_filter.mp hp).2; omega
  have child (p) (hp:p∈A) (hn:g p≠1) : g p∈P :=
    let h := (hg p).2.2.1 hn
    inside _ h.1 h.2.1 h.2.2 p (full p hp) (hg p).1
  have neq (p) (hp:g p∈A) : g p≠1 := (pr _ (full _ hp)).1.ne_one
  have dbl (p) (hp:p∈A) (h:g p∈A) : 2*g p≤p+1 :=
    let hc := (hg p).2.2.1 (neq _ h)
    two_mul_le hc.1 hc.2.1 (pr p (full _ hp)).1 (pr p (full _ hp)).2 (hg p).1
  have inj (p) (hp:p∈A) (q) (hq:q∈A) (hn:g p≠1) (eq:g p=g q) : p=q :=
    let hc := (hg p).2.2.1 hn
    unique _ hc.1 hc.2.1 hc.2.2 _ (full _ hp) _ (full _ hq) (hg p).1 (eq ▸ (hg q).1)
  let V := A.filter fun p=>g p∉A
  let D := V.filter fun p=>g p≠1
  let L := V.filter fun p=>¬g p≠1
  have path : (∏p∈A,mass p) ≤ ∏p∈V,B p :=
    path_bound g B A.card A rfl (fun p hp => (pr _ (full _ hp)).1.pos)
      (fun p hp h => by have := dbl _ hp h; have := (pr _ (full _ h)).1.two_le; omega)
      (fun p hp q hq h eq => inj _ hp _ hq (neq _ h) eq)
      (fun p hp => one_add_le_B (pr _ (full _ hp)).1.two_le)
      (fun p hp h => B_step (pr _ (full _ h)).1.two_le (dbl _ hp h))
  have maps (p) (hp:p∈D) : g p∈U := by
    obtain ⟨hv,hn⟩ := mem_filter.mp hp
    obtain ⟨ha,hout⟩ := mem_filter.mp hv
    have hP := child _ ha hn
    have leT : g p≤T := by
      by_contra hl
      exact hout (mem_filter.mpr ⟨hP,hl⟩)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hP,leT⟩,?_⟩
    intro q hq hd
    have hc := (hg p).2.2.1 hn
    have eq := unique _ hc.1 hc.2.1 hc.2.2 _ (full _ ha) _ (mem_filter.mp hq).1 (hg p).1 hd
    have := (mem_filter.mp hq).2
    have := large _ ha
    omega
  have size : D.card ≤ U.card := card_le_card_of_injOn g maps (fun p hp q hq eq =>
    inj _ (mem_filter.mp (mem_filter.mp hp).1).1 _ (mem_filter.mp (mem_filter.mp hq).1).1 (mem_filter.mp hp).2 eq)
  have dcap : (∏p∈D,B p) ≤ (B T)^U.card := by
    calc
      _ ≤ ∏ _p∈D,B T := prod_le_prod (fun p hp => B_nonneg (pr _ (full _
        (mem_filter.mp (mem_filter.mp hp).1).1)).1.one_lt.le)
        (fun p hp => B_anti hT (large _ (mem_filter.mp (mem_filter.mp hp).1).1).le)
      _ = _ := prod_const _
      _ ≤ _ := pow_le_pow_right₀ bone size
  have lcap : (∏p∈L,B p) ≤ cap := by
    apply smooth (fun p hp => (pr p (full _ (mem_filter.mp (mem_filter.mp hp).1).1)).1) (fun p hp => large _ (mem_filter.mp (mem_filter.mp hp).1).1)
    intro p hp
    have ha := (mem_filter.mp (mem_filter.mp hp).1).1
    have hn : g p=1 := by simpa using (mem_filter.mp hp).2
    obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=p+1) (z:=257) (by omega)
      (fun c hc ho hd => mem_singleton.mp ((hg p).2.1 hn c hc ho hd))
    refine ⟨k,j,?_,h⟩
    by_contra! hk0
    have hk0 : k=0 := by omega
    rw [hk0,pow_zero,one_mul] at h
    obtain ⟨q,hq⟩ := (pr p (full p ha)).1.odd_of_ne_two (pr p (full p ha)).2
    obtain ⟨r,hr⟩ := Odd.pow (by decide : Odd 257) (n:=j)
    omega
  have pcap : (∏p∈A,mass p)≤(B T)^U.card*cap := by
    apply path.trans
    rw [←prod_filter_mul_prod_filter_not V (fun p=>g p≠1)]
    exact mul_le_mul dcap lcap (prod_nonneg fun p hp => B_nonneg
      (pr _ (full _ (mem_filter.mp (mem_filter.mp hp).1).1)).1.one_lt.le) (pow_nonneg (zero_le_one.trans bone) _)
  rw [←prod_filter_mul_prod_filter_not P (fun p=>p≤T), mul_assoc]
  exact mul_le_mul_of_nonneg_left pcap (prod_nonneg fun p _ => by positivity)



theorem prime_side_cut {T a e : ℕ} {cap : ℚ} {P F : Finset ℕ} (hT : 2≤T)
    (smooth : ∀{L : Finset ℕ}, (∀p∈L,p.Prime) → (∀ x∈L,T<x) →
      (∀ x∈L,∃ k j : ℕ,1≤k ∧ x+1=2^k*257^j) → (∏x∈L,B x)≤cap)
    (pr : ∀p∈P,p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (sub : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1→q∈F) :
    let S := F.filter fun p=>p≤T
    (∏p∈F,mass p)≤(∏p∈S,mass p)*(B T)^S.card*cap := by
  classical
  have hk : ∀ w : ℕ,w.Prime → w∣257^e → w∈({257}:Finset ℕ) :=
    fun w hw hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hw (by norm_num)).mp
      (hw.dvd_of_dvd_pow hd))
  obtain ⟨supply,_,uniq,_,_,_,_,_⟩ := facts pr hk bal
  have narrow := prime_actual_cut hT smooth (P:=F) (fun p hp => pr p (sub hp))
    (fun q pq q2 qz p hp d => closed p hp q (supply q pq q2 qz p (sub hp) d) d)
    (fun q pq q2 qz p hp r hr => uniq q pq q2 qz p (sub hp) r (sub hr))
  have base : 1≤B T := by
    have pos : (0:ℚ)<(T:ℚ)-1 := by apply sub_pos.mpr; exact_mod_cast (show 1<T by omega)
    apply (le_div_iff₀ pos).mpr
    linarith
  have positive : 0≤cap := by
    have h := smooth (L:=∅) (by simp) (by simp) (by simp)
    simpa using (zero_le_one.trans (by simpa using h : (1:ℚ)≤cap))
  let S := F.filter fun p=>p≤T
  let U := S.filter fun p=>∀q∈S,¬p∣q+1
  have size : U.card≤S.card := card_le_card (filter_subset _ _)
  have mpos : 0≤∏p∈S,mass p := prod_nonneg fun p _ => by positivity
  exact narrow.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ base size) mpos) positive)

theorem prime_known_parent_cut {T a e : ℕ} {cap : ℚ} {P F K Q : Finset ℕ} (hT : 2 ≤ T)
    (smooth : ∀{L : Finset ℕ}, (∀p∈L,p.Prime) → (∀x ∈ L, T < x) →
      (∀x ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ x+1 = 2^k*257^j) → (∏x ∈ L, B x) ≤ cap)
    (pr : ∀p ∈ P, p.Prime ∧ p ≠ 2)
    (bal : (2^a+1)*(1+257^e)*(∏p ∈ P,(p+1))=2^(a+1)*257^e*(∏p ∈ P,p))
    (sub : F ⊆ P) (closed : ∀p ∈ F, ∀q ∈ P, q ∣ p+1 → q ∈ F)
    (forced : K ⊆ F.filter (· ≤ T)) (possible : F.filter (· ≤ T) ⊆ Q) :
    (∏p ∈ F, mass p) ≤ (∏p ∈ Q, mass p)*(B T)^(Q.filter (fun p=>∀q∈K,¬p∣q+1)).card*cap := by
  classical
  have hk : ∀ w : ℕ,w.Prime → w∣257^e → w∈({257}:Finset ℕ) :=
    fun w hw hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hw (by norm_num)).mp
      (hw.dvd_of_dvd_pow hd))
  obtain ⟨supply,_,uniq,_,_,_,_,_⟩ := facts pr hk bal
  have raw := prime_actual_cut hT smooth (P:=F) (fun p hp => pr p (sub hp))
    (fun q pq q2 qz p hp d => closed p hp q (supply q pq q2 qz p (sub hp) d) d)
    (fun q pq q2 qz p hp r hr => uniq q pq q2 qz p (sub hp) r (sub hr))
  let S := F.filter (· ≤ T)
  have roots : S.filter (fun p=>∀q∈S,¬p∣q+1) ⊆ Q.filter (fun p=>∀q∈K,¬p∣q+1) := by
    intro p hp
    have h := mem_filter.mp hp
    exact mem_filter.mpr ⟨possible h.1, fun q hq=> h.2 q (forced hq)⟩
  have bone : 1 ≤ B T := by
    have pos : (0:ℚ)<(T:ℚ)-1 := by apply sub_pos.mpr; exact_mod_cast (show 1<T by omega)
    apply (le_div_iff₀ pos).mpr
    linarith
  have cpos : 0 ≤ cap := by
    have h := smooth (L:=∅) (by simp) (by simp) (by simp)
    exact zero_le_one.trans (by simpa using h)
  have mmono : (∏p∈S,mass p) ≤ ∏p∈Q,mass p :=
    prod_le_prod_of_subset_of_one_le possible (fun _ _ => by unfold mass; positivity)
      (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  apply raw.trans
  apply mul_le_mul_of_nonneg_right _ cpos
  exact mul_le_mul mmono (pow_le_pow_right₀ bone (card_le_card roots))
    (pow_nonneg (zero_le_one.trans bone) _) (prod_nonneg fun _ _ => by unfold mass; positivity)

#print axioms prime_known_parent_cut
end JointClosedCut
