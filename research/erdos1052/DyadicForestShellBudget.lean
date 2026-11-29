import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Choose
import Mathlib.Tactic.SplitIfs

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

end FixedCoreShell
