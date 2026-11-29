import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.Tactic

/-! Bounds for the part above a cutoff of a closed part of a squarefree repeat-257 ordinary forest. -/

namespace JointClosedCut
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
abbrev B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
abbrev mass (p : ℕ) : ℚ := 1+1/(p:ℚ)
private theorem fixed_fibre {L : Finset ℕ} {T j s : ℕ} (H : 3 ≤ 2^s * 257^j)
    (low : 2^s*257^j ≤ T) (shape : ∀ x ∈ L, ∃ k, x+1=2^k*257^j)
    (large : ∀ x ∈ L, T<x) :
    (∏ x ∈ L, B x) ≤ ((2^s*257^j : ℕ):ℚ)/(((2^s*257^j : ℕ):ℚ)-2) := by
  apply fiber_bound H
  intro x hx
  obtain ⟨k,h⟩ := shape x hx
  have hs : s<k := by
    by_contra! hk
    have := Nat.mul_le_mul_right (257^j) (Nat.pow_le_pow_right (by decide : 0<2) hk)
    have := large x hx
    omega
  refine ⟨k-s,by omega,?_⟩
  rw [h,←mul_assoc,←pow_add,Nat.sub_add_cancel hs.le]

theorem smooth_100000000 {L : Finset ℕ} (large : ∀ x ∈ L,100000000<x)
    (shape : ∀ x ∈ L, ∃ k j : ℕ, 1≤k ∧ x+1=2^k*257^j) :
    (∏ x ∈ L,B x) ≤ (99999999:ℚ)/99999978 := by
  classical
  choose! k j h using shape
  let F (n : ℕ) := L.filter fun x => j x = n
  let R := L.filter fun x => 4 ≤ j x
  have split : (∏ x ∈ L,B x) = (∏ x ∈ F 0,B x)*(∏ x ∈ F 1,B x)*(∏ x ∈ F 2,B x)*(∏ x ∈ F 3,B x)*(∏ x ∈ R,B x) := by
    have bucket : ∀ n, (L.filter fun x => n ≤ j x) =
        (F n) ∪ (L.filter fun x => n+1 ≤ j x) := by
      intro n; ext x
      simp only [F, mem_union, mem_filter]
      constructor
      · rintro ⟨hx,hle⟩
        by_cases he : j x=n
        · exact Or.inl ⟨hx,he⟩
        · exact Or.inr ⟨hx,by omega⟩
      · rintro (⟨hx,he⟩|⟨hx,he⟩) <;> exact ⟨hx,by omega⟩
    have step (n : ℕ) : (∏ x ∈ L.filter (fun x => n ≤ j x),B x) =
        (∏ x ∈ F n,B x)*(∏ x ∈ L.filter (fun x => n+1 ≤ j x),B x) := by
      rw [bucket n, prod_union]
      exact disjoint_left.mpr fun x ha hb => by
        have := (mem_filter.mp (show x∈ L.filter (fun x=> j x=n) from ha)).2
        have := (mem_filter.mp hb).2
        omega
    have h0 := step 0
    simp only [Nat.zero_le,filter_true, Nat.zero_add] at h0
    rw [h0,step 1,step 2,step 3]
    change _ = _ * ∏ x ∈ L.filter (fun x=>4≤j x),B x
    ring
  have fixed (n s : ℕ) (h1 : 3 ≤ 2^s*257^n) (h2 : 2^s*257^n≤100000000) :=
    fixed_fibre (L:=F n) h1 h2 (fun x hx => by
      obtain ⟨hxL,he⟩ := mem_filter.mp (show x∈ L.filter (fun x=>j x=n) from hx)
      exact ⟨k x,he ▸ (h x hxL).2⟩) (fun x hx => large x (mem_filter.mp hx).1)
  have bound0 := fixed 0 26 (by decide) (by decide)
  have bound1 := fixed 1 18 (by decide) (by decide)
  have bound2 := fixed 2 10 (by decide) (by decide)
  have bound3 := fixed 3 2 (by decide) (by decide)
  have d := zleaf_bound (z:=257) (by decide) 4 (by decide) R (fun x hx =>
    ⟨k x,j x,(h x (mem_filter.mp hx).1).1,(mem_filter.mp hx).2,(h x (mem_filter.mp hx).1).2⟩)
  have nonneg {K : Finset ℕ} (hK : K ⊆ L) : 0 ≤ ∏ x ∈ K,B x :=
    prod_nonneg fun x hx => B_nonneg (by have := large x (hK hx); omega)
  have prod1 := mul_le_mul bound0 bound1 (nonneg (filter_subset _ _)) (by norm_num)
  have prod2 := mul_le_mul prod1 bound2 (nonneg (filter_subset _ _)) (by norm_num)
  have prod3 := mul_le_mul prod2 bound3 (nonneg (filter_subset _ _)) (by norm_num)
  have hD := mul_le_mul prod3 d (nonneg (filter_subset _ _)) (by norm_num)
  rw [split]
  exact hD.trans (by norm_num)

theorem smooth_100000000000 {L : Finset ℕ} (large : ∀ x ∈ L,100000000000<x)
    (shape : ∀ x ∈ L, ∃ k j : ℕ, 1≤k ∧ x+1=2^k*257^j) :
    (∏ x ∈ L,B x) ≤ (99999999999:ℚ)/99999999974 := by
  classical
  choose! k j h using shape
  let F (n : ℕ) := L.filter fun x => j x = n
  let R := L.filter fun x => 5 ≤ j x
  have split : (∏ x ∈ L,B x) = (∏ x ∈ F 0,B x)*(∏ x ∈ F 1,B x)*(∏ x ∈ F 2,B x)*(∏ x ∈ F 3,B x)*(∏ x ∈ F 4,B x)*(∏ x ∈ R,B x) := by
    have bucket : ∀ n, (L.filter fun x => n ≤ j x) =
        (F n) ∪ (L.filter fun x => n+1 ≤ j x) := by
      intro n; ext x
      simp only [F, mem_union, mem_filter]
      constructor
      · rintro ⟨hx,hle⟩
        by_cases he : j x=n
        · exact Or.inl ⟨hx,he⟩
        · exact Or.inr ⟨hx,by omega⟩
      · rintro (⟨hx,he⟩|⟨hx,he⟩) <;> exact ⟨hx,by omega⟩
    have step (n : ℕ) : (∏ x ∈ L.filter (fun x => n ≤ j x),B x) =
        (∏ x ∈ F n,B x)*(∏ x ∈ L.filter (fun x => n+1 ≤ j x),B x) := by
      rw [bucket n, prod_union]
      exact disjoint_left.mpr fun x ha hb => by
        have := (mem_filter.mp (show x∈ L.filter (fun x=> j x=n) from ha)).2
        have := (mem_filter.mp hb).2
        omega
    have h0 := step 0
    simp only [Nat.zero_le,filter_true, Nat.zero_add] at h0
    rw [h0,step 1,step 2,step 3,step 4]
    change _ = _ * ∏ x ∈ L.filter (fun x=>5≤j x),B x
    ring
  have fixed (n s : ℕ) (h1 : 3 ≤ 2^s*257^n) (h2 : 2^s*257^n≤100000000000) :=
    fixed_fibre (L:=F n) h1 h2 (fun x hx => by
      obtain ⟨hxL,he⟩ := mem_filter.mp (show x∈ L.filter (fun x=>j x=n) from hx)
      exact ⟨k x,he ▸ (h x hxL).2⟩) (fun x hx => large x (mem_filter.mp hx).1)
  have bound0 := fixed 0 36 (by decide) (by decide)
  have bound1 := fixed 1 28 (by decide) (by decide)
  have bound2 := fixed 2 20 (by decide) (by decide)
  have bound3 := fixed 3 12 (by decide) (by decide)
  have bound4 := fixed 4 4 (by decide) (by decide)
  have d := zleaf_bound (z:=257) (by decide) 5 (by decide) R (fun x hx =>
    ⟨k x,j x,(h x (mem_filter.mp hx).1).1,(mem_filter.mp hx).2,(h x (mem_filter.mp hx).1).2⟩)
  have nonneg {K : Finset ℕ} (hK : K ⊆ L) : 0 ≤ ∏ x ∈ K,B x :=
    prod_nonneg fun x hx => B_nonneg (by have := large x (hK hx); omega)
  have prod1 := mul_le_mul bound0 bound1 (nonneg (filter_subset _ _)) (by norm_num)
  have prod2 := mul_le_mul prod1 bound2 (nonneg (filter_subset _ _)) (by norm_num)
  have prod3 := mul_le_mul prod2 bound3 (nonneg (filter_subset _ _)) (by norm_num)
  have prod4 := mul_le_mul prod3 bound4 (nonneg (filter_subset _ _)) (by norm_num)
  have hD := mul_le_mul prod4 d (nonneg (filter_subset _ _)) (by norm_num)
  rw [split]
  exact hD.trans (by norm_num)

theorem smooth_10000000000000 {L : Finset ℕ} (large : ∀ x ∈ L,10000000000000<x)
    (shape : ∀ x ∈ L, ∃ k j : ℕ, 1≤k ∧ x+1=2^k*257^j) :
    (∏ x ∈ L,B x) ≤ (9999999999999:ℚ)/9999999999970 := by
  classical
  choose! k j h using shape
  let F (n : ℕ) := L.filter fun x => j x = n
  let R := L.filter fun x => 6 ≤ j x
  have split : (∏ x ∈ L,B x) = (∏ x ∈ F 0,B x)*(∏ x ∈ F 1,B x)*(∏ x ∈ F 2,B x)*(∏ x ∈ F 3,B x)*(∏ x ∈ F 4,B x)*(∏ x ∈ F 5,B x)*(∏ x ∈ R,B x) := by
    have bucket : ∀ n, (L.filter fun x => n ≤ j x) =
        (F n) ∪ (L.filter fun x => n+1 ≤ j x) := by
      intro n; ext x
      simp only [F, mem_union, mem_filter]
      constructor
      · rintro ⟨hx,hle⟩
        by_cases he : j x=n
        · exact Or.inl ⟨hx,he⟩
        · exact Or.inr ⟨hx,by omega⟩
      · rintro (⟨hx,he⟩|⟨hx,he⟩) <;> exact ⟨hx,by omega⟩
    have step (n : ℕ) : (∏ x ∈ L.filter (fun x => n ≤ j x),B x) =
        (∏ x ∈ F n,B x)*(∏ x ∈ L.filter (fun x => n+1 ≤ j x),B x) := by
      rw [bucket n, prod_union]
      exact disjoint_left.mpr fun x ha hb => by
        have := (mem_filter.mp (show x∈ L.filter (fun x=> j x=n) from ha)).2
        have := (mem_filter.mp hb).2
        omega
    have h0 := step 0
    simp only [Nat.zero_le,filter_true, Nat.zero_add] at h0
    rw [h0,step 1,step 2,step 3,step 4,step 5]
    change _ = _ * ∏ x ∈ L.filter (fun x=>6≤j x),B x
    ring
  have fixed (n s : ℕ) (h1 : 3 ≤ 2^s*257^n) (h2 : 2^s*257^n≤10000000000000) :=
    fixed_fibre (L:=F n) h1 h2 (fun x hx => by
      obtain ⟨hxL,he⟩ := mem_filter.mp (show x∈ L.filter (fun x=>j x=n) from hx)
      exact ⟨k x,he ▸ (h x hxL).2⟩) (fun x hx => large x (mem_filter.mp hx).1)
  have bound0 := fixed 0 43 (by decide) (by decide)
  have bound1 := fixed 1 35 (by decide) (by decide)
  have bound2 := fixed 2 27 (by decide) (by decide)
  have bound3 := fixed 3 19 (by decide) (by decide)
  have bound4 := fixed 4 11 (by decide) (by decide)
  have bound5 := fixed 5 3 (by decide) (by decide)
  have d := zleaf_bound (z:=257) (by decide) 6 (by decide) R (fun x hx =>
    ⟨k x,j x,(h x (mem_filter.mp hx).1).1,(mem_filter.mp hx).2,(h x (mem_filter.mp hx).1).2⟩)
  have nonneg {K : Finset ℕ} (hK : K ⊆ L) : 0 ≤ ∏ x ∈ K,B x :=
    prod_nonneg fun x hx => B_nonneg (by have := large x (hK hx); omega)
  have prod1 := mul_le_mul bound0 bound1 (nonneg (filter_subset _ _)) (by norm_num)
  have prod2 := mul_le_mul prod1 bound2 (nonneg (filter_subset _ _)) (by norm_num)
  have prod3 := mul_le_mul prod2 bound3 (nonneg (filter_subset _ _)) (by norm_num)
  have prod4 := mul_le_mul prod3 bound4 (nonneg (filter_subset _ _)) (by norm_num)
  have prod5 := mul_le_mul prod4 bound5 (nonneg (filter_subset _ _)) (by norm_num)
  have hD := mul_le_mul prod5 d (nonneg (filter_subset _ _)) (by norm_num)
  rw [split]
  exact hD.trans (by norm_num)

theorem actual_cut {T : ℕ} {cap : ℚ} {P : Finset ℕ} (hT : 2≤T)
    (smooth : ∀{L : Finset ℕ}, (∀ x∈L,T<x) →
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
    apply smooth (fun p hp => large _ (mem_filter.mp (mem_filter.mp hp).1).1)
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



theorem side_cut {T a e : ℕ} {cap : ℚ} {P F : Finset ℕ} (hT : 2≤T)
    (smooth : ∀{L : Finset ℕ}, (∀ x∈L,T<x) →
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
  have narrow := actual_cut hT smooth (P:=F) (fun p hp => pr p (sub hp))
    (fun q pq q2 qz p hp d => closed p hp q (supply q pq q2 qz p (sub hp) d) d)
    (fun q pq q2 qz p hp r hr => uniq q pq q2 qz p (sub hp) r (sub hr))
  have base : 1≤B T := by
    have pos : (0:ℚ)<(T:ℚ)-1 := by apply sub_pos.mpr; exact_mod_cast (show 1<T by omega)
    apply (le_div_iff₀ pos).mpr
    linarith
  have positive : 0≤cap := by
    have h := smooth (L:=∅) (by simp) (by simp)
    simpa using (zero_le_one.trans (by simpa using h : (1:ℚ)≤cap))
  let S := F.filter fun p=>p≤T
  let U := S.filter fun p=>∀q∈S,¬p∣q+1
  have size : U.card≤S.card := card_le_card (filter_subset _ _)
  have mpos : 0≤∏p∈S,mass p := prod_nonneg fun p _ => by positivity
  exact narrow.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ base size) mpos) positive)

#print axioms side_cut
#print axioms smooth_10000000000000
end JointClosedCut
