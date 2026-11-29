import PrimeIndexFirstBranch

/-! A single root of the initial repeated-257 source forces two ordinary
children within the first seven successive binary shifts. -/
namespace RepeatedBaseElevenFork
open Finset LargestChildForest

private theorem residues (r : ℕ) :
    257^(2^r)%11=4 ∨ 257^(2^r)%11=5 ∨ 257^(2^r)%11=3 ∨ 257^(2^r)%11=9 := by
  induction r with
  | zero => decide
  | succ n ih =>
    rw [pow_succ 2 n,pow_mul,pow_two,Nat.mul_mod]
    rcases ih with h|h|h|h <;> rw [h] <;> decide

private theorem obstruction_table : ∀k : Fin 11,
    (2*(1+256*k.val))%11 ∈ ([5,6,4,10]:List ℕ) →
    ∃h : Fin 8, (1+2^(8-h.val)*k.val)%11=0 := by decide +kernel

private theorem charge_table : ∀k : Fin 257, (2*(1+256*k.val))%257=1 →
    ∀j : Fin 7, (1+2^(8-j.val)*k.val+1)%257≠0 := by decide +kernel

private theorem residue512 {r : ℕ} (hr : 1≤r) : 257^(2^r)%512=1 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  have h : 257^2 ≡ 1 [MOD 512] := by decide
  rw [pow_succ 2 s,Nat.mul_comm (2^s) 2,pow_mul]
  simpa [Nat.ModEq] using h.pow (2^s)

theorem arithmetic {r A : ℕ} (hr : 1≤r) (seed : 2*A=257^(2^r)+1) :
    ∃(x : ℕ→ℕ) (h : ℕ), h≤7 ∧ x 0=A ∧ ¬(x h).Prime ∧
      (∀j<h,1<x (j+1)) ∧ (∀j<h,Odd (x (j+1))) ∧
      (∀j<h,x j+1=2*x (j+1)) ∧ (∀j<h,¬257∣x j+1) := by
  let k := 257^(2^r)/512
  have rem := residue512 hr
  have quo := Nat.mod_add_div (257^(2^r)) 512
  have root : A=1+256*k := by dsimp [k]; omega
  have exp : 2≤2^r := (Nat.pow_le_pow_right (by decide : 0<2) hr : 2^1≤2^r)
  have big : 66049≤257^(2^r) := Nat.pow_le_pow_right (by decide : 0<257) exp
  have bigk : 6≤k := by omega
  let x := fun j : ℕ => 1+2^(8-j)*k
  have head : x 0=A := by norm_num [x]; exact root.symm
  have root_mod (m : ℕ) : 2*(1+256*(k%m)) ≡ 2*A [MOD m] := by
    rw [root]
    exact (((Nat.mod_modEq k m).mul_left 256).add_left 1).mul_left 2
  have row_mod (j m : ℕ) : 1+2^(8-j)*(k%m) ≡ x j [MOD m] :=
    ((Nat.mod_modEq k m).mul_left _).add_left 1
  have lit : (2*A)%11 ∈ ([5,6,4,10]:List ℕ) := by
    rw [seed,Nat.add_mod]
    rcases residues r with h|h|h|h <;> rw [h] <;> decide
  have input11 : (2*(1+256*(k%11)))%11 ∈ ([5,6,4,10]:List ℕ) := by
    rw [show (2*(1+256*(k%11)))%11=(2*A)%11 from root_mod 11]
    exact lit
  obtain ⟨h,zero⟩ := obstruction_table ⟨k%11,Nat.mod_lt _ (by decide)⟩ input11
  have cap : h.val≤7 := by have := h.isLt; omega
  have er (j : ℕ) (hj : j≤7) : 2≤2^(8-j) :=
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤8-j) : 2^1≤2^(8-j))
  have huge (j : ℕ) (hj : j≤7) : 11<x j := by
    have hmul := Nat.mul_le_mul (er j hj) bigk
    dsimp [x]
    omega
  have enddiv : 11∣x h.val := by
    apply Nat.dvd_of_mod_eq_zero
    exact Eq.trans (Eq.symm (row_mod h.val 11 : _ = _)) zero
  have last : ¬(x h.val).Prime := fun pr =>
    (Nat.ne_of_lt (huge _ cap)) ((Nat.prime_dvd_prime_iff_eq (by norm_num) pr).mp enddiv)
  have powerDiv : 257∣257^(2^r) := dvd_pow_self 257 (by positivity)
  have input257 : (2*(1+256*(k%257)))%257=1 := by
    calc
      _ = (2*A)%257 := root_mod _
      _ = _ := by rw [seed,Nat.add_mod,Nat.mod_eq_zero_of_dvd powerDiv]
  refine ⟨x,h.val,cap,head,last,fun j hj => by have := huge (j+1) (by omega); omega,?_,?_,?_⟩
  · intro j hj
    have hj' : j≤6 := by omega
    refine ⟨2^(6-j)*k,?_⟩
    interval_cases j <;> norm_num [x] <;> omega
  · intro j hj
    have hj' : j≤6 := by omega
    interval_cases j <;> norm_num [x] <;> omega
  · intro j hj dv
    have j7 : j<7 := by omega
    have no := charge_table ⟨k%257,Nat.mod_lt _ (by decide)⟩ input257 ⟨j,j7⟩
    exact no (Eq.trans ((row_mod j 257).add_right 1 : _ = _) (Nat.mod_eq_zero_of_dvd dv))

theorem forced_fork {P : Finset ℕ} {F e A r : ℕ} (G : Forest P F e) (hr : 1≤r)
    (seed : 2*A=257^(2^r)+1) (head : A∈P) :
    ∃(x : ℕ→ℕ) (j : ℕ), x 0=A ∧ j<7 ∧ (∀i≤j,x i∈P) ∧
      (∀i<j,x i+1=2*x (i+1)) ∧
      ∃p∈P,∃q∈P,p∣x j+1 ∧ q∣x j+1 ∧ p<q := by
  obtain ⟨x,h,cap,eq,last,big,odd,edge,free⟩ := arithmetic hr seed
  have absent : x h∉P := fun hp => last (G.ordinary _ hp).1
  obtain ⟨j,less,vis,fork⟩ := PrimeIndexFirstBranch.first_branch G x (fun _=>1)
    (eq ▸ head) absent big odd (by simpa using edge) free
  exact ⟨x,j,eq,by omega,vis,fun i hi=>edge i (hi.trans less),fork⟩

theorem distinct_roots_or_fork {P : Finset ℕ} {A e r : ℕ} (G : Forest P A e)
    (hr : 1≤r) (seed : 2*A=257^(2^r)+1) :
    (∃p∈P,∃q∈P,p∣A ∧ q∣A ∧ p<q) ∨
    (∃(x : ℕ→ℕ) (j : ℕ), x 0=A ∧ j<7 ∧ (∀i≤j,x i∈P) ∧
      (∀i<j,x i+1=2*x (i+1)) ∧ ∃p∈P,∃q∈P,p∣x j+1 ∧ q∣x j+1 ∧ p<q) := by
  classical
  let S := factors P A
  have root : A=∏v∈S,v := G.root_product
  have exp : 2≤2^r := (Nat.pow_le_pow_right (by decide : 0<2) hr : 2^1≤2^r)
  have big : 66049≤257^(2^r) := Nat.pow_le_pow_right (by decide : 0<257) exp
  have nonempty : S.Nonempty := by
    by_contra none
    rw [not_nonempty_iff_eq_empty.mp none,prod_empty] at root
    omega
  have last := pick_mem nonempty
  obtain ⟨hp,hd⟩ := mem_filter.mp last
  by_cases some : (sides S).Nonempty
  · obtain ⟨q,hq⟩ := some
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    obtain ⟨qc,qd⟩ := mem_filter.mp mem
    exact Or.inl ⟨q,qc,pick S,hp,qd,hd,(le_pick mem).lt_of_ne ne⟩
  · rw [split,not_nonempty_iff_eq_empty.mp some,prod_empty,one_mul] at root
    exact Or.inr (forced_fork G hr seed (root ▸ hp))

theorem roots_and_forks_le_leaves {P : Finset ℕ} {A e : ℕ} (G : Forest P A e) :
    (factors P A).card+(P.filter (fun p=>1<(children P p).card)).card ≤
      (P.filter (fun p=>children P p=∅)).card := by
  classical
  have dis : (P : Set ℕ).PairwiseDisjoint (children P) := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro r hr hr'
    exact ne (G.owner r (mem_filter.mp hr).1 p hp q hq (mem_filter.mp hr).2 (mem_filter.mp hr').2)
  have sub : P.biUnion (children P) ⊆ P \ factors P A := by
    intro r hr
    obtain ⟨p,hp,mem⟩ := mem_biUnion.mp hr
    exact mem_sdiff.mpr ⟨(mem_filter.mp mem).1,fun h => G.root_free r h p hp (mem_filter.mp mem).2⟩
  have edges := card_le_card sub
  have rsub : factors P A⊆P := filter_subset _ _
  rw [card_biUnion dis,card_sdiff_of_subset rsub] at edges
  have small := card_le_card rsub
  have credit := sum_le_sum (s:=P)
    (f:=fun p=>1+(if 1<(children P p).card then 1 else 0 : ℕ))
    (g:=fun p=>(children P p).card+(if (children P p).card=0 then 1 else 0 : ℕ))
    (fun p _ => by split_ifs <;> omega)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,Nat.cast_id] at credit
  simp only [card_eq_zero] at credit
  omega

theorem two_leaves {P : Finset ℕ} {A e r : ℕ} (G : Forest P A e)
    (hr : 1≤r) (seed : 2*A=257^(2^r)+1) :
    2≤(P.filter (fun p=>children P p=∅)).card := by
  classical
  have bound := roots_and_forks_le_leaves G
  rcases distinct_roots_or_fork G hr seed with pair|fork
  · obtain ⟨p,hp,q,hq,pd,qd,lt⟩ := pair
    have enough : 1<(factors P A).card := one_lt_card.mpr
      ⟨p,mem_filter.mpr ⟨hp,pd⟩,q,mem_filter.mpr ⟨hq,qd⟩,lt.ne⟩
    omega
  · obtain ⟨x,j,eq,_,vis,_,p,hp,q,hq,pd,qd,lt⟩ := fork
    have root : 0<(factors P A).card := card_pos.mpr
      ⟨A,mem_filter.mpr ⟨eq ▸ vis 0 (Nat.zero_le _),dvd_rfl⟩⟩
    have branched : 1<(children P (x j)).card := one_lt_card.mpr
      ⟨p,mem_filter.mpr ⟨hp,pd⟩,q,mem_filter.mpr ⟨hq,qd⟩,lt.ne⟩
    have pos : 0<(P.filter (fun p=>1<(children P p).card)).card := card_pos.mpr
      ⟨x j,mem_filter.mpr ⟨vis j le_rfl,branched⟩⟩
    omega

#print axioms roots_and_forks_le_leaves
#print axioms two_leaves
#print axioms distinct_roots_or_fork
#print axioms arithmetic
#print axioms forced_fork
end RepeatedBaseElevenFork
