import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Prime.Basic

namespace WideThreePotential
open Finset
open scoped Classical

def rank (r : ℕ) : ℕ :=
  [0,0,2,2,4,0,5,0,0,4,0,5,1,5,0,0,3,4,3,6,0,0,0,1,4,0,3,3,0,0,0,3,0,4,4][r]?.getD 0

def potential (q : ℕ) := rank (q%35)

private theorem table : ∀ r t : Fin 35, r.val%5≠0 → r.val%7≠0 → t.val%5≠0 → t.val%7≠0 →
    ((t.val+1)%35=(2*r.val)%35 → rank t≤rank r) ∧
    ((t.val+1)%35=(8*r.val)%35 → rank t+1≤rank r) := by decide +kernel

private theorem cap (q : ℕ) : potential q≤6 := by
  have checked : ∀ r : Fin 35, rank r.val≤6 := by decide +kernel
  exact checked ⟨q%35,Nat.mod_lt _ (by decide)⟩

theorem step {q p b : ℕ} (q5 : ¬5∣q) (q7 : ¬7∣q) (p5 : ¬5∣p) (p7 : ¬7∣p)
    (small : b=1 ∨ b=3) (eq : p+1=2^b*q) :
    potential p + (if b=3 then 1 else 0) ≤ potential q := by
  have lift (u : ℕ) (k : ℕ) (d : k∣35) (h : ¬k∣u) : u%35%k≠0 := by
    rw [Nat.mod_mod_of_dvd u d]
    exact fun z => h (Nat.dvd_of_mod_eq_zero z)
  have pair := table ⟨q%35,Nat.mod_lt _ (by decide)⟩ ⟨p%35,Nat.mod_lt _ (by decide)⟩
    (lift _ _ (by decide) q5) (lift _ _ (by decide) q7)
    (lift _ _ (by decide) p5) (lift _ _ (by decide) p7)
  have congr (z : ℕ) (hz : p+1=z*q) : (p%35+1)%35=(z*(q%35))%35 := by
    have a : (p%35+1)%35=(p+1)%35 := by simp
    have b' : (z*(q%35))%35=(z*q)%35 := by simp
    rw [a,b',hz]
  rcases small with rfl|rfl
  · exact (by simpa only [potential,show (1:ℕ)≠3 by decide,if_false,Nat.add_zero] using pair.1 (congr 2 eq))
  · exact (by simpa [potential] using pair.2 (congr 8 eq))

/-- Good unary parents consume distinct ordinary child labels. Their modular
potential telescopes globally, even when other vertices branch arbitrarily. -/
theorem forest_count (T G W : Finset ℕ) (q b : ℕ → ℕ) (sub : G⊆T)
    (inside : ∀p∈G,q p∈T) (own : Set.InjOn q G)
    (wide : W⊆T) (tag : ∀p∈G, p∈W ↔ b p=3)
    (localStep : ∀p∈G,potential p+(if b p=3 then 1 else 0)≤potential (q p)) :
    W.card ≤ 7*(T \ G).card := by
  classical
  have lhs := Finset.sum_le_sum localStep
  have im : G.image q⊆T := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact inside p hp
  have total : ∑p∈G,potential (q p) ≤ ∑p∈T,potential p := by
    rw [←Finset.sum_image own]
    exact Finset.sum_le_sum_of_subset_of_nonneg im (fun _ _ _ => Nat.zero_le _)
  have add := Finset.sum_sdiff sub (f:=potential)
  have rest : ∑p∈T \ G,potential p ≤ (T \ G).card*6 := by
    simpa using
      (Finset.sum_le_sum (s:=T \ G) (fun p _ => cap p))
  let U := G.filter (fun p=>b p=3)
  have ct : (∑p∈G,if b p=3 then 1 else 0)=U.card  := by
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  have cover : W ⊆ U ∪ (T \ G) := by
    intro p hp
    by_cases pg : p∈G
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨pg,(tag p pg).mp hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨wide hp,pg⟩)
  have card := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  rw [Finset.sum_add_distrib,ct] at lhs
  omega

#print axioms step
#print axioms forest_count
end WideThreePotential

namespace WideThreePotential
open Finset
open scoped Classical

private theorem sum_indicator (T : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑p∈T,if P p then 1 else 0)=(T.filter P).card := by
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]

theorem branches_le_leaves (T : Finset ℕ) (D : ℕ → Finset ℕ)
    (inside : ∀p∈T, D p⊆T) (own : (T:Set ℕ).PairwiseDisjoint D) :
    (T.filter (fun p=>2≤(D p).card)).card ≤ (T.filter (fun p=>(D p).card=0)).card := by
  have sub : T.biUnion D ⊆ T := by
    intro x hx
    obtain ⟨p,hp,h⟩ := Finset.mem_biUnion.mp hx
    exact inside p hp h
  have budget := Finset.card_le_card sub
  rw [Finset.card_biUnion own] at budget
  have each (p : ℕ) (_ : p∈T) : (if 2≤(D p).card then 1 else 0)+1 ≤
      (D p).card+(if (D p).card=0 then 1 else 0) := by split_ifs <;> omega
  have sums := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sum_indicator,sum_indicator] at sums
  rw [←Finset.card_eq_sum_ones T] at sums
  omega

/-- At most one ordinary parent can consume any given ordinary child. -/
private theorem users (T : Finset ℕ) (D : ℕ → Finset ℕ)
    (own : (T:Set ℕ).PairwiseDisjoint D) (q : ℕ) :
    (T.filter (fun p=>q∈D p)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp z hz
  obtain ⟨pt,pm⟩ := Finset.mem_filter.mp hp
  obtain ⟨zt,zm⟩ := Finset.mem_filter.mp hz
  by_contra diff
  exact Finset.disjoint_left.mp (own pt zt diff) pm zm

private theorem single_label (T : Finset ℕ) (q : ℕ) : (T.filter (fun p=>p=q)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro p hp z hz
  exact (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hz).2.symm

/-- The shift factorization, disjoint-child forest and three unmarked
even-exponent exceptions convert the rank bound into a width bound.
H counts precisely the primes for which 32 divides the shift. -/
theorem width_to_five (T : Finset ℕ) (D : ℕ → Finset ℕ) (b c : ℕ → ℕ)
    (prime : ∀p∈T,p.Prime) (positive : ∀p∈T,0<b p)
    (shift : ∀p∈T,p+1=2^(b p)*257^(c p)*∏q∈D p,q)
    (inside : ∀p∈T, D p⊆T) (own : (T:Set ℕ).PairwiseDisjoint D)
    (evenCap : (T.filter (fun p=>c p=0 ∧ b p%2=0)).card≤3) :
    (T.filter (fun p=>2≤b p)).card ≤
      14*(T.filter (fun p=>5≤b p)).card + 14*(T.filter (fun p=>c p≠0)).card +63 := by
  classical
  let H := T.filter (fun p=>5≤b p)
  let M := T.filter (fun p=>c p≠0)
  let E := T.filter (fun p=>c p=0 ∧ b p%2=0)
  let B := T.filter (fun p=>2≤(D p).card)
  let L := T.filter (fun p=>(D p).card=0)
  let A := T.filter (fun p=>p=5)
  let Z := T.filter (fun p=>p=7)
  let V := T.filter (fun p=>5∈D p)
  let Y := T.filter (fun p=>7∈D p)
  let W := T.filter (fun p=>2≤b p)
  let bad := H∪M∪E∪B∪A∪Z∪V∪Y
  let G := T \ bad
  let q (p : ℕ) := if h : (D p).Nonempty then h.choose else 0
  have only {p : ℕ} (pt : p∈T) (notH : p∉H) (notM : p∉M) (notE : p∉E) :
      c p=0 ∧ (b p=1 ∨ b p=3) := by
    have hi : ¬5≤b p := fun h=>notH (Finset.mem_filter.mpr ⟨pt,h⟩)
    have cz : c p=0 := by by_contra nz; exact notM (Finset.mem_filter.mpr ⟨pt,nz⟩)
    have od : b p%2≠0 := fun e=>notE (Finset.mem_filter.mpr ⟨pt,cz,e⟩)
    exact ⟨cz,by have := positive p pt; omega⟩
  have small_leaf {p : ℕ} (pt : p∈T) (empty : D p=∅) (nz : c p=0) (lo : b p<5) :
      p=3 ∨ p=7 := by
    have eq := shift p pt
    rw [nz,pow_zero,mul_one,empty,Finset.prod_empty,mul_one] at eq
    have bp := positive p pt
    rcases (show b p=1 ∨ b p=2 ∨ b p=3 ∨ b p=4 by omega) with h|h|h|h <;>
      rw [h] at eq <;> norm_num at eq
    · have pp := (prime p pt).two_le; omega
    · omega
    · omega
    · have e : p=15 := by omega
      have pr := prime p pt; rw [e] at pr; exact (show ¬Nat.Prime 15 by decide) pr |>.elim
  have lsub : L⊆H∪M∪(T.filter (fun p=>p=3))∪Z := by
    intro p hp
    obtain ⟨pt,card⟩ := Finset.mem_filter.mp hp
    by_cases high : 5≤b p
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨pt,high⟩)))
    by_cases mark : c p≠0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨pt,mark⟩)))
    rcases small_leaf pt (Finset.card_eq_zero.mp card) (not_not.mp mark) (by omega) with e|e
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨pt,e⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨pt,e⟩)
  have lbound : L.card≤H.card+M.card+2 := by
    have sub := Finset.card_le_card lsub
    have := Finset.card_union_le (H∪M∪(T.filter (fun p=>p=3))) Z
    have := Finset.card_union_le (H∪M) (T.filter (fun p=>p=3))
    have := Finset.card_union_le H M
    have a := single_label T 3
    have z : Z.card≤1 := single_label T 7
    omega
  have add8 : bad.card≤H.card+M.card+E.card+B.card+A.card+Z.card+V.card+Y.card := by
    dsimp only [bad]
    repeat' apply LE.le.trans (Finset.card_union_le _ _) <;> gcongr
  have bb : B.card≤L.card := branches_le_leaves T D inside own
  have ee : E.card≤3 := evenCap
  have aa : A.card≤1 := single_label T 5
  have zz : Z.card≤1 := single_label T 7
  have vv : V.card≤1 := users T D own 5
  have yy : Y.card≤1 := users T D own 7
  have db : bad.card≤2*H.card+2*M.card+9 := by omega
  have rules {p : ℕ} (pg : p∈G) : q p∈D p ∧ c p=0 ∧ (b p=1 ∨ b p=3) ∧
      D p={q p} ∧ p≠5 ∧ p≠7 ∧ q p≠5 ∧ q p≠7 := by
    obtain ⟨pt,off⟩ := Finset.mem_sdiff.mp pg
    change p∉H∪M∪E∪B∪A∪Z∪V∪Y at off
    simp only [Finset.mem_union,not_or] at off
    rcases off with ⟨⟨⟨⟨⟨⟨⟨oh,om⟩,oe⟩,ob⟩,oa⟩,oz⟩,ov⟩,oy⟩
    obtain ⟨cz,bs⟩ := only pt oh om oe
    have pn5 : p≠5 := fun e=>oa (Finset.mem_filter.mpr ⟨pt,e⟩)
    have pn7 : p≠7 := fun e=>oz (Finset.mem_filter.mpr ⟨pt,e⟩)
    have nh : ¬2≤(D p).card := fun h=>ob (Finset.mem_filter.mpr ⟨pt,h⟩)
    have non : (D p).Nonempty := by
      by_contra no
      have em := Finset.not_nonempty_iff_eq_empty.mp no
      have eq := shift p pt
      rw [em,Finset.prod_empty,mul_one,cz,pow_zero,mul_one] at eq
      rcases bs with h|h <;> rw [h] at eq <;> norm_num at eq
      · have pp := (prime p pt).two_le; omega
      · omega
    have qm : q p∈D p := by simpa [q,non] using non.choose_spec
    have one : D p={q p} := by
      ext w
      constructor
      · intro wm
        exact Finset.mem_singleton.mpr ((Finset.card_le_one.mp (by omega : (D p).card≤1)) w wm _ qm)
      · rintro h; exact (Finset.mem_singleton.mp h) ▸ qm
    exact ⟨qm,cz,bs,one,pn5,pn7,
      fun eq=>ov (Finset.mem_filter.mpr ⟨pt,eq ▸ qm⟩),
      fun eq=>oy (Finset.mem_filter.mpr ⟨pt,eq ▸ qm⟩)⟩
  have gt : G⊆T := Finset.sdiff_subset
  have available (p) (pg : p∈G) : q p∈T := inside p (gt pg) (rules pg).1
  have uq : Set.InjOn q G := by
    intro p hp z hz eq
    by_contra diff
    exact Finset.disjoint_left.mp (own (gt hp) (gt hz) diff) (rules hp).1 (eq ▸ (rules hz).1)
  have tag (p) (pg : p∈G) : p∈W ↔ b p=3 := by
    have bs := (rules pg).2.2.1
    simp only [W,Finset.mem_filter,gt pg,true_and]
    omega
  have notdiv {r x : ℕ} (rp : r.Prime) (xp : x.Prime) (ne : x≠r) : ¬r∣x :=
    fun d=>ne ((Nat.prime_dvd_prime_iff_eq rp xp).mp d).symm
  have localStep (p) (pg : p∈G) : potential p+(if b p=3 then 1 else 0)≤potential (q p) := by
    obtain ⟨_,cz,bs,one,p5,p7,q5,q7⟩ := rules pg
    have pq := prime _ (available _ pg)
    have pp := prime _ (gt pg)
    have eq := shift p (gt pg)
    rw [cz,pow_zero,mul_one,one,Finset.prod_singleton] at eq
    exact step (notdiv (by decide) pq q5) (notdiv (by decide) pq q7)
      (notdiv (by decide) pp p5) (notdiv (by decide) pp p7) bs eq
  have total := forest_count T G W q b gt available uq (Finset.filter_subset _ _) tag localStep
  have rem : T \ G ⊆ bad := by
    intro p hp
    obtain ⟨pt,off⟩ := Finset.mem_sdiff.mp hp
    by_contra no
    exact off (Finset.mem_sdiff.mpr ⟨pt,no⟩)
  change W.card≤14*H.card+14*M.card+63
  have := Finset.card_le_card rem
  omega

#print axioms width_to_five
end WideThreePotential

namespace WideThreePotential
open Finset
open scoped Classical

private theorem contributor (S : Finset ℕ) (h : (∏q∈S,q)%3=2) : ∃q∈S,q%3=2 := by
  classical
  induction S using Finset.induction_on with
  | empty => norm_num at h
  | @insert a s off ih =>
    by_cases two : a%3=2
    · exact ⟨a,Finset.mem_insert_self _ _,two⟩
    rw [Finset.prod_insert off,Nat.mul_mod] at h
    have opts : a%3=0 ∨ a%3=1 := by omega
    rcases opts with z|o
    · simp [z] at h
    · simp [o] at h
      obtain ⟨q,hq,qr⟩ := ih h
      exact ⟨q,Finset.mem_insert_of_mem hq,qr⟩

theorem even_shift_cap (T : Finset ℕ) (D : ℕ → Finset ℕ) (b c : ℕ → ℕ)
    (prime : ∀p∈T,p.Prime)
    (shift : ∀p∈T,p+1=2^(b p)*257^(c p)*∏q∈D p,q)
    (inside : ∀p∈T,D p⊆T) (own : (T:Set ℕ).PairwiseDisjoint D) :
    (T.filter (fun p=>c p=0 ∧ b p%2=0)).card≤3 := by
  classical
  have owner {p z q : ℕ} (hp : p∈T) (hz : z∈T) (h : q∈D p) (k : q∈D z) : p=z := by
    by_contra diff; exact Finset.disjoint_left.mp (own hp hz diff) h k
  have useThree {p : ℕ} (hp : p∈T) (rem : p%3=2) : 3∈D p := by
    have hd : 3∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
    rw [shift p hp] at hd
    have three : Nat.Prime 3 := by decide
    obtain a|k := three.dvd_mul.mp hd
    · obtain x|y := three.dvd_mul.mp a
      · exact (show ¬(3:ℕ)∣2 by decide) (three.dvd_of_dvd_pow x) |>.elim
      · exact (show ¬(3:ℕ)∣257 by decide) (three.dvd_of_dvd_pow y) |>.elim
    · obtain ⟨q,hq,dv⟩ := (three.prime.dvd_finsetProd_iff _).mp k
      have eq := (Nat.prime_dvd_prime_iff_eq three (prime q (inside p hp hq))).mp dv
      exact eq ▸ hq
  have rare {p z : ℕ} (hp : p∈T) (hz : z∈T) (pr : p%3=2) (zr : z%3=2) : p=z :=
    owner hp hz (useThree hp pr) (useThree hz zr)
  let A := T.filter (fun p=>p=3)
  let B := T.filter (fun p=>p%3=2)
  let C := T.filter (fun p=>c p=0 ∧ b p%2=0 ∧ p%3=1)
  have ba : B.card≤1 := by
    apply Finset.card_le_one.mpr
    intro p hp z hz
    exact rare (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hz).1
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hz).2
  have supplies {p : ℕ} (hp : p∈C) : ∃q∈D p,q%3=2 := by
    obtain ⟨pt,cz,even,one⟩ := Finset.mem_filter.mp hp
    have eq := shift p pt
    rw [cz,pow_zero,mul_one] at eq
    have e : b p=2*(b p/2) := by omega
    have pow : 2^(b p)%3=1 := by
      have four : (2:ℕ)^2 ≡ 1 [MOD 3] := by decide
      rw [e,pow_mul]
      exact (by simpa only [one_pow] using four.pow (b p/2) : (2^2)^(b p/2) ≡ 1 [MOD 3])
    have same := congrArg (fun x : ℕ => x%3) eq
    change (p+1)%3=(2^(b p)*(∏q∈D p,q))%3 at same
    rw [Nat.add_mod,Nat.mul_mod,pow,one] at same
    apply contributor
    simpa using same.symm
  have ca : C.card≤1 := by
    apply Finset.card_le_one.mpr
    intro p hp z hz
    have pt := (Finset.mem_filter.mp hp).1
    have zt := (Finset.mem_filter.mp hz).1
    obtain ⟨q,hq,rq⟩ := supplies hp
    obtain ⟨w,hw,rw'⟩ := supplies hz
    have eq := rare (inside p pt hq) (inside z zt hw) rq rw'
    exact owner pt zt hq (eq ▸ hw)
  have sub : T.filter (fun p=>c p=0 ∧ b p%2=0)⊆A∪B∪C := by
    intro p hp
    obtain ⟨pt,cz,even⟩ := Finset.mem_filter.mp hp
    by_cases zero : p%3=0
    · have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (prime p pt)).mp
        (Nat.dvd_of_mod_eq_zero zero)
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨pt,eq.symm⟩))
    by_cases two : p%3=2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨pt,two⟩))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨pt,cz,even,by omega⟩)
  have s := Finset.card_le_card sub
  have x := Finset.card_union_le (A∪B) C
  have y := Finset.card_union_le A B
  have aa : A.card≤1 := single_label T 3
  omega

theorem width_unconditional (T : Finset ℕ) (D : ℕ → Finset ℕ) (b c : ℕ → ℕ)
    (prime : ∀p∈T,p.Prime) (positive : ∀p∈T,0<b p)
    (shift : ∀p∈T,p+1=2^(b p)*257^(c p)*∏q∈D p,q)
    (inside : ∀p∈T,D p⊆T) (own : (T:Set ℕ).PairwiseDisjoint D) :
    (T.filter (fun p=>2≤b p)).card ≤
      14*(T.filter (fun p=>5≤b p)).card + 14*(T.filter (fun p=>c p≠0)).card +63 :=
  width_to_five T D b c prime positive shift inside own (even_shift_cap T D b c prime shift inside own)

#print axioms even_shift_cap
#print axioms width_unconditional
end WideThreePotential
