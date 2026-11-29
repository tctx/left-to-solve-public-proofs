import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Choose
import Mathlib.Tactic.SplitIfs
namespace OriginalSupply
open Finset
theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h


end OriginalSupply



namespace GeneralCoreMarkBudget
open Finset

/-- Every noncoprime shift supplies a separate factor of the fixed odd core. -/
theorem power_le {P : Finset ℕ} {K K' a : ℕ} (pos : 0 < K) (odd : Odd K)
    (pr : ∀ p ∈ P, Nat.Prime p) (outside : ∀ p ∈ P, ¬p ∣ K)
    (balance : (2^a+1)*K'*(∏ p∈P, (p+1))=2^(a+1)*K*(∏ p∈P,p)) :
    2^(P.filter (fun p => ¬ Nat.Coprime K (p+1))).card ≤ K := by
  let M := P.filter (fun p => ¬ Nat.Coprime K (p+1))
  let F := fun p : ℕ => Nat.gcd K (p+1)
  let G := ∏ p ∈ M, F p
  have sub : M ⊆ P := Finset.filter_subset _ _
  have every (p : ℕ) (hp : p ∈ M) : 2 ≤ F p := by
    have notone : F p ≠ 1 := (Finset.mem_filter.mp hp).2
    have hpos : 0 < F p := Nat.gcd_pos_of_pos_left _ pos
    omega
  have lower : 2^M.card ≤ G := by
    simpa only [Finset.prod_const] using
      (Finset.prod_le_prod (fun (_ : ℕ) _ => Nat.zero_le 2) every)
  have shift : G ∣ ∏ p∈P, (p+1) :=
    (Finset.prod_dvd_prod_of_dvd (s:=M) F (fun p => p+1)
      (fun p _ => Nat.gcd_dvd_right K (p+1))).trans
      (Finset.prod_dvd_prod_of_subset M P (fun p => p+1) sub)
  have rhs := dvd_mul_of_dvd_right shift ((2^a+1)*K')
  rw [balance] at rhs
  have copProd : Nat.Coprime K (∏ p∈P,p) :=
    Nat.coprime_prod_right_iff.mpr fun p hp => ((pr p hp).coprime_iff_not_dvd.mpr (outside p hp)).symm
  have cop {b : ℕ} (h : Nat.Coprime K b) : Nat.Coprime G b :=
    Nat.coprime_prod_left_iff.mpr fun p _ => h.coprime_dvd_left (Nat.gcd_dvd_left K (p+1))
  have rhs' := (cop copProd).dvd_of_dvd_mul_right rhs
  have dk : G ∣ K := (cop ((Nat.coprime_two_right.mpr odd).pow_right (a+1))).dvd_of_dvd_mul_left rhs'
  exact lower.trans (Nat.le_of_dvd pos dk)

theorem card_lt {P : Finset ℕ} {K K' a : ℕ} (pos : 0 < K) (odd : Odd K)
    (pr : ∀ p ∈ P, Nat.Prime p) (outside : ∀ p ∈ P, ¬p ∣ K)
    (balance : (2^a+1)*K'*(∏ p∈P, (p+1))=2^(a+1)*K*(∏ p∈P,p)) :
    (P.filter (fun p => ¬ Nat.Coprime K (p+1))).card < K :=
  (Nat.lt_pow_self (by decide : 1<2)).trans_le (power_le pos odd pr outside balance)

#print axioms power_le
#print axioms card_lt

end GeneralCoreMarkBudget


namespace FixedCoreShell
open Finset Function
open scoped Classical

/-- Along an upward path, shifted labels at least double. -/
private theorem grow_iterate (up : ℕ → ℕ) (grow : ∀ x, 2*x ≤ up x) (x n : ℕ) :
    2^n*x ≤ up^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.pow_succ, Nat.mul_comm (2^n) 2]
    calc 2 * 2^n*x = 2*(2^n*x) := Nat.mul_assoc _ _ _
         _ ≤ 2*up^[n] x := Nat.mul_le_mul_left _ ih
         _ ≤ _ := grow _

private theorem same_shell_ordered {up : ℕ → ℕ} (grow : ∀ x, 2*x ≤ up x)
    {x m n H : ℕ} (ord : m≤n) (lo : H≤up^[m] x) (hi : up^[n] x<2*H) :
    m=n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ord
  cases d with
  | zero => simp
  | succ d =>
    have g := grow_iterate up grow (up^[m] x) (d+1)
    have power : 2 ≤ 2^(d+1) := by
      calc 2 = 2^1 := by decide
           _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    have le := Nat.mul_le_mul_right (up^[m] x) power
    rw [Nat.add_comm m,Function.iterate_add_apply] at hi
    omega

/-- Send every shifted prime in a shell to a descendant leaf. Unique upward ancestry
and doubling certify that no two shell vertices use the same leaf. -/
theorem shell_card_le {up leaf depth : ℕ → ℕ} (grow : ∀ x, 2*x ≤ up x)
    {S L : Finset ℕ} {H : ℕ} (shell : ∀x∈S, H≤x ∧ x<2*H)
    (lands : ∀x∈S, leaf x∈L) (path : ∀x∈S, up^[depth x] (leaf x)=x) :
    S.card ≤ L.card := by
  apply Finset.card_le_card_of_injOn leaf (fun _ hx => lands _ hx)
  intro x hx y hy same
  have px := path x hx
  have py := path y hy
  rw [←same] at py
  have eq : depth x=depth y := by
    rcases le_total (depth x) (depth y) with xy|yx
    · exact same_shell_ordered (x:=leaf x) (H:=H) grow xy (by rw [px]; exact (shell x hx).1) (by rw [py]; exact (shell y hy).2)
    · exact (same_shell_ordered (x:=leaf x) (H:=H) grow yx (by rw [py]; exact (shell y hy).1) (by rw [px]; exact (shell x hx).2)).symm
  rw [eq] at px
  exact px.symm.trans py

#print axioms shell_card_le

/-- Every shell of a finite prime forest injects into its smaller terminal vertices.
Labels are shifted down by one, so the edge inequality has no additive error. -/
theorem forest_shell {P : Finset ℕ} (edge : ℕ → ℕ → Prop)
    (pos : ∀x∈P, 0<x)
    (grows : ∀ {c p}, c∈P → p∈P → edge c p → 2*c≤p)
    (unique : ∀ {c p q}, c∈P → p∈P → q∈P → edge c p → edge c q → p=q)
    (H : ℕ) :
    (P.filter (fun p => H≤p ∧ p<2*H)).card ≤
      (P.filter (fun c => c<2*H ∧ ¬∃ d∈P, edge d c)).card := by
  classical
  let up (c : ℕ) := if h : ∃p∈P, c∈P ∧ edge c p then h.choose else 2*c
  have grow (c : ℕ) : 2*c≤up c := by
    dsimp only [up]
    split_ifs with h
    · exact grows h.choose_spec.2.1 h.choose_spec.1 h.choose_spec.2.2
    · exact le_rfl
  have link {c p} (hc : c∈P) (hp : p∈P) (e : edge c p) : up c=p := by
    have h : ∃q∈P, c∈P ∧ edge c q := ⟨p,hp,hc,e⟩
    dsimp only [up]
    rw [dif_pos h]
    exact unique hc h.choose_spec.1 hp h.choose_spec.2.2 e
  have bottom (p : ℕ) : p∈P → ∃ c n : ℕ, c∈P ∧ c≤p ∧
      (¬∃ d∈P, edge d c) ∧ up^[n] c=p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp
      by_cases ex : ∃d∈P, edge d p
      · obtain ⟨d,hd,e⟩ := ex
        have big := grows hd hp e
        have dp : d<p := by have := pos d hd; omega
        obtain ⟨c,n,hc,cd,term,reach⟩ := ih d dp hd
        exact ⟨c,n+1,hc,cd.trans dp.le,term,by rw [Function.iterate_succ_apply',reach,link hd hp e]⟩
      · exact ⟨p,0,hp,le_rfl,ex,rfl⟩
  choose! leaf depth hl hle ht reach using bottom
  apply shell_card_le (H:=H) (up:=up) (leaf:=leaf) (depth:=depth) grow
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · intro x hx
    obtain ⟨mem,_,hi⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hl x mem, (hle x mem).trans_lt hi, ht x mem⟩
  · intro x hx
    exact reach x (Finset.mem_filter.mp hx).1

#print axioms forest_shell


/-- Once the marked leaves are counted, an entire dyadic shell has only
logarithmically many candidates. Here c is the prime label minus one. -/
theorem forest_shell_budget {P marks : Finset ℕ} (edge : ℕ → ℕ → Prop)
    (pos : ∀x∈P, 0<x)
    (grows : ∀ {c p}, c∈P → p∈P → edge c p → 2*c≤p)
    (unique : ∀ {c p q}, c∈P → p∈P → q∈P → edge c p → edge c q → p=q)
    (form : ∀c∈P, (¬∃d∈P,edge d c) → c∈marks ∨ ∃b : ℕ, c+2=2^b)
    (s : ℕ) : (P.filter (fun x => 2^s≤x ∧ x<2*2^s)).card ≤ marks.card+(s+1) := by
  classical
  let L := P.filter (fun c => c<2*2^s ∧ ¬∃d∈P,edge d c)
  let U := L \ marks
  have shape (c : ℕ) (hc : c∈U) : ∃b : ℕ, c+2=2^b := by
    obtain ⟨hL,hm⟩ := Finset.mem_sdiff.mp hc
    obtain ⟨hp,_,terminal⟩ := Finset.mem_filter.mp hL
    exact (form c hp terminal).resolve_left hm
  choose! b hb using shape
  have rangeB (c : ℕ) (hc : c∈U) : 0<b c ∧ b c≤s+1 := by
    have eq := hb c hc
    have hL := (Finset.mem_sdiff.mp hc).1
    obtain ⟨hp,less,_⟩ := Finset.mem_filter.mp hL
    have cp := pos c hp
    constructor
    · by_contra! hn
      have z : b c=0 := by omega
      simp only [z, Nat.pow_zero] at eq
      omega
    · by_contra! large
      have ht : 2^(s+2) ≤ 2^(b c) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpos := Nat.two_pow_pos s
      rw [show 2^(s+2)=4*2^s by rw [Nat.pow_add, Nat.mul_comm]] at ht
      omega
  have count : U.card≤s+1 := by
    have le : U.card ≤ (Finset.range (s+1)).card := by
      apply Finset.card_le_card_of_injOn (fun c => b c-1)
      · intro c hc
        apply Finset.mem_range.mpr
        change b c-1 < s+1
        have := rangeB c hc
        omega
      · intro c hc d hd same
        have cp := (rangeB c hc).1
        have dp := (rangeB d hd).1
        change b c-1=b d-1 at same
        have beq : b c=b d := by omega
        have ceq := hb c hc
        have deq := hb d hd
        rw [beq] at ceq
        omega
    simpa using le
  have cover : L⊆marks∪U := by
    intro c hc
    by_cases hm : c∈marks
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hc,hm⟩)
  exact (forest_shell edge pos grows unique (2^s)).trans
    ((Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left count _)))

#print axioms forest_shell_budget


/-- Specialize the dyadic forest theorem to the actual ordinary-prime
relation: an edge means that the smaller prime divides the larger shift. -/
theorem prime_shell {K : ℕ} (P : Finset ℕ)
    (pr : ∀p∈P,p.Prime ∧ p≠2)
    (closed : ∀r, r.Prime → r≠2 → ¬r∣K → ∀p∈P, r∣p+1 → r∈P)
    (own : ∀r∈P, ∀p∈P, ∀q∈P, r∣p+1 → r∣q+1 → p=q) (s : ℕ) :
    (P.filter (fun p => 2^s≤p-1 ∧ p-1<2*2^s)).card ≤
    (P.filter (fun p => ¬K.Coprime (p+1))).card+(s+1) := by
  classical
  let shift (p : ℕ) := p-1
  let S := P.image shift
  let M := P.filter (fun p => ¬K.Coprime (p+1))
  have restore (p : ℕ) (hp : p∈P) : shift p+1=p := by
    have := (pr p hp).1.pos
    dsimp [shift]; omega
  have member (c : ℕ) : c∈S ↔ c+1∈P := by
    constructor
    · intro hc
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
      rwa [restore p hp]
    · intro hc
      exact Finset.mem_image.mpr ⟨c+1,hc,by simp [shift]⟩
  let edge (c p : ℕ) := c+1∣(p+1)+1
  have positive (c : ℕ) (hc : c∈S) : 0<c := by
    have := (pr _ ((member c).mp hc)).1.two_le
    omega
  have grows {c p : ℕ} (hc : c∈S) (hp : p∈S) (d : edge c p) : 2*c≤p := by
    obtain ⟨k,hk⟩ := d
    have pc := pr _ ((member c).mp hc)
    have pp := pr _ ((member p).mp hp)
    obtain ⟨u,hu⟩ := pc.1.odd_of_ne_two pc.2
    obtain ⟨v,hv⟩ := pp.1.odd_of_ne_two pp.2
    have two : 2≤k := by
      by_contra! h
      have cases : k=0 ∨ k=1 := by omega
      rcases cases with rfl|rfl <;> simp only [Nat.mul_zero,Nat.mul_one] at hk <;> omega
    have := Nat.mul_le_mul_left (c+1) two
    omega
  have unique {c p q : ℕ} (hc : c∈S) (hp : p∈S) (hq : q∈S) (d : edge c p) (f : edge c q) :
      p=q := by
    have := own _ ((member c).mp hc) _ ((member p).mp hp) _ ((member q).mp hq) d f
    omega
  have form (c : ℕ) (hc : c∈S) (terminal : ¬∃d∈S,edge d c) :
      c∈M.image shift ∨ ∃b : ℕ, c+2=2^b := by
    have pc := (member c).mp hc
    by_cases mark : ¬K.Coprime ((c+1)+1)
    · exact Or.inl (Finset.mem_image.mpr ⟨c+1,Finset.mem_filter.mpr ⟨pc,mark⟩,by simp [shift]⟩)
    right
    have clean : K.gcd ((c+1)+1)=1 := not_not.mp mark
    obtain ⟨b,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : (c+1)+1≠0)
    refine ⟨b,?_⟩
    by_cases one : u=1
    · simpa [one] using eq
    obtain ⟨r,rp,du⟩ := Nat.exists_prime_and_dvd one
    have dv : r∣(c+1)+1 := eq ▸ dvd_mul_of_dvd_right du _
    have two : r≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr du)
    have away : ¬r∣K := by
      intro d
      exact rp.not_dvd_one (clean ▸ Nat.dvd_gcd d dv)
    have rr := closed r rp two away _ pc dv
    have mem : shift r∈S := Finset.mem_image.mpr ⟨r,rr,rfl⟩
    exact (terminal ⟨shift r, mem, by change shift r+1∣_; rwa [restore r rr]⟩).elim
  have core := forest_shell_budget (marks:=M.image shift) edge positive grows unique form s
  have le : (P.filter (fun p => 2^s≤p-1 ∧ p-1<2*2^s)).card ≤
      (S.filter (fun c => 2^s≤c ∧ c<2*2^s)).card := by
    apply Finset.card_le_card_of_injOn shift
    · intro p hp
      obtain ⟨mem,rng⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,mem,rfl⟩,rng⟩
    · intro p hp q hq same
      have pfix := restore p (Finset.mem_filter.mp hp).1
      have qfix := restore q (Finset.mem_filter.mp hq).1
      omega
  exact le.trans (core.trans (Nat.add_le_add_right Finset.card_image_le _))

#print axioms prime_shell

end FixedCoreShell
namespace FixedCoreShell
theorem shell_of_balance {P : Finset ℕ} {K K' a : ℕ} (pos : 0 < K) (odd : Odd K)
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (outside : ∀ p ∈ P, ¬p ∣ K)
    (balance : (2^a+1)*K'*(∏ p∈P, (p+1))=2^(a+1)*K*(∏ p∈P,p)) (s : ℕ) :
    (P.filter (fun p => 2^s ≤ p-1 ∧ p-1 < 2*2^s)).card ≤ Nat.log 2 K + (s+1) := by
  have supply := OriginalSupply.facts (N := K.primeFactors) pr
    (fun c hc div => Nat.mem_primeFactors.mpr ⟨hc, div, pos.ne'⟩) balance
  have except (r : ℕ) (away : ¬r ∣ K) : r ∉ K.primeFactors :=
    fun h => away (Nat.dvd_of_mem_primeFactors h)
  have shell := prime_shell (K := K) P pr
    (fun r hr h2 away => supply.1 r hr h2 (except r away))
    (fun r hr => supply.2.2.1 r (pr r hr).1 (pr r hr).2 (except r (outside r hr))) s
  have budget := GeneralCoreMarkBudget.power_le pos odd (fun p hp => (pr p hp).1) outside balance
  exact shell.trans (Nat.add_le_add_right (Nat.le_log_of_pow_le (by decide) budget) _)

#print axioms shell_of_balance
end FixedCoreShell
