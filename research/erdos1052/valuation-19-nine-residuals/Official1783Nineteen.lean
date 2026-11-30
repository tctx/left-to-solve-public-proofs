import JointOuterBalanceCases
import AnyLayerJoint
import Support1783
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2

/-! Connect the valuation-nineteen 1783 assignment to the exact mass windows. -/
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

namespace Official1783Nineteen

def radius : ℚ := 1/2^80

def Window (P : Finset ℕ) : Prop :=
  ∃ T⊆P, (∀p∈P,∀q∈P,q∣p+1 → (p∈T ↔ q∈T)) ∧
    ∃ D : ℕ, 1≤D ∧ D≤524288 ∧
      let R := (257:ℚ)^D / 2^(Nat.log2 (257^D))
      let M := ∏p∈T,((p:ℚ)+1)/(p:ℚ)
      let N := ∏p∈P\T,((p:ℚ)+1)/(p:ℚ)
      2/R-radius<M ∧ M<2/R+radius ∧ R-radius<N ∧ N<R+radius

private theorem small_error {b n : ℕ} (hb : 2≤b) (hn : 84≤n) :
    0<1/(b:ℚ)^n ∧ 1/(b:ℚ)^n≤radius/16 := by
  have eq : radius/16=1/(2:ℚ)^84 := by norm_num [radius]
  rw [eq]
  have base : (2:ℚ)≤b := by exact_mod_cast hb
  have lower : (2:ℚ)^84≤(b:ℚ)^n :=
    (pow_le_pow_left₀ (by norm_num) base _).trans (pow_le_pow_right₀ (by linarith) hn)
  constructor
  · exact one_div_pos.mpr (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℚ)<2) base) _)
  · exact one_div_le_one_div_of_le (by positivity) lower

private theorem split_1783_residue {e : ℕ} (h : e%1048576=524288) :
    32≤e ∧ e=524288*(2*(e/1048576)+1) := by
  have z := Nat.mod_add_div e 1048576
  rw [h] at z
  constructor
  · calc
      32 ≤ 524288 := by decide
      _ ≤ 524288 + 1048576*(e/1048576) := Nat.le_add_right _ _
      _ = e := z
  · exact z.symm.trans (by ring)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem of_no_window
    (guard : ∀d:ℕ, 1≤d → d≤524288 → 1+radius<JointSearch.ratio d ∧ JointSearch.ratio d<2-radius)
    (kill : ∀ {a e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) →
      (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p) →
      JointOuterInventory.mandatoryCore .present1783⊆P → ¬Window P) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2.H2 := by
  classical
  refine ⟨83,?_⟩
  intro n hn rep _ _ ha24 d3 d5 d7 d13 d19 d31 d37 d61 d127 d151 d223 d1783 gap _ residue
  by_cases small : padicValNat 2 n ≤ 83
  · exact small
  exfalso
  have a84 : 84≤n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact Nat.lt_of_not_ge small
  obtain ⟨zd,simple⟩ := simple_of_unique_repeated hn.2.ne' rep
  have zp : Nat.Prime 257 := by norm_num
  obtain ⟨pp,bal⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨zp,zd,hn.2.ne'⟩)
    (by decide) simple
  let P := (n.primeFactors.erase 2).filter (fun p=>p∉({257}:Finset ℕ))
  have ordinary {p : ℕ} (pr : p.Prime) (p2 : p≠2) (pz : p≠257) (hd : p∣n) : p∈P :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pr,hd,hn.2.ne'⟩⟩,by simpa using pz⟩
  have divides {p : ℕ} (hp : p∈P) : p∣n :=
    Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hp).1)
  have req : Support1783.required⊆P := by
    intro p hp
    simp only [Support1783.required,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply ordinary (by norm_num) (by decide) (by decide) <;> assumption
  have nz607 : ¬607∣n := fun d=>by
    have := gap 607 (by norm_num) (by decide) (by decide) d (by decide)
    exact (by decide : ¬651≤607) this
  have banned : ∀q∈Support1783.forbidden,q∉P := by
    intro q hq hp
    have hd := divides hp
    have ne : q≠257 := by simpa using (mem_filter.mp hp).2
    simp only [Support1783.forbidden,mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact d13 hd
    · exact d37 hd
    · exact d61 hd
    · exact d127 hd
    · exact d151 hd
    · exact ne rfl
    · exact nz607 hd
  let u := 2*(n.factorization 257 / 1048576)+1
  have hu : Odd u := ⟨n.factorization 257 / 1048576,rfl⟩
  obtain ⟨e32,eu⟩ := split_1783_residue residue
  change n.factorization 257=524288*u at eu
  obtain ⟨h991,h4111⟩ := Support1783.forced (a:=n.factorization 2) (e:=n.factorization 257) (P:=P) pp bal ((by decide : 24≤84).trans a84) e32 req banned
  have core : JointOuterInventory.mandatoryCore .present1783 ⊆ P := by
    intro p hp
    have unpack : ∀q∈JointOuterInventory.mandatoryCore .present1783,
        q∈Support1783.required ∨ q=991 ∨ q=4111 := by decide +kernel
    rcases unpack p hp with h|rfl|rfl
    · exact req h
    · exact h991
    · exact h4111
  have ordP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257 := fun p hp=>⟨(pp p hp).1,(pp p hp).2,
    by simpa using (mem_filter.mp hp).2⟩
  apply kill ordP bal core
  rw [eu] at bal
  have posu : 0<u := Nat.zero_lt_succ _
  have high : 84≤524288*u := (by decide : 84≤524288).trans (Nat.le_mul_of_pos_right _ posu)
  exact RepeatedSource257.joint_of_layer (t:=524288) (δ:=radius) (P:=P) (a:=n.factorization 2) (u:=u) (by decide : 0<524288) hu (by norm_num [radius])
    (small_error (b:=257) (n:=524288) (by decide) (by decide)) (small_error (b:=2) (by decide) a84)
    (small_error (b:=257) (by decide) high) guard ordP bal

#print axioms of_no_window
end Official1783Nineteen
