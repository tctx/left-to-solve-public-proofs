import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.Tactic

/-! Residues of unary ordinary edges in a unitary-perfect factor inventory. -/

namespace SingleLeaf255
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 10000 in
private theorem residue_table : ∀ k : Fin 8, ∀ r : Fin 255,
    (2^k.val*r.val)%255=2 → (r.val%3=2 → r.val=5) →
    (r.val%5=4 → r.val=19) → r.val%17 ≠ 16 → r.val=1 ∧ k.val=1 := by
  decide +kernel

private theorem pow_cycle (n : ℕ) : 2^n ≡ 2^(n%8) [MOD 255] := by
  have h : 2^8 ≡ 1 [MOD 255] := by decide
  have hc := h.pow (n/8)
  rw [one_pow] at hc
  calc
    2^n = 2^(n%8) * (2^8)^(n/8) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
    _ ≡ 2^(n%8)*1 [MOD 255] := hc.mul_left _
    _ = _ := mul_one _

theorem rigid_edge {m e p q b c : ℕ} {P : Finset ℕ}
    (pr : ∀ t∈P,t.Prime ∧ t≠2)
    (E : (2^m+1)*(1+257^e)*∏t∈P,(t+1)=2^(m+1)*257^e*∏t∈P,t)
    (h5 : 5∈P) (h19 : 19∈P) (child : q∈P ∨ q=1)
    (head : p%255=1) (edge : p+1=2^b*257^c*q) :
    q%255=1 ∧ (b+c)%8=1 := by
  classical
  have hk : ∀ t : ℕ, t.Prime → t∣257^e → t∈({257}:Finset ℕ) :=
    fun t ht hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq ht (by norm_num)).mp
      (ht.dvd_of_dvd_pow hd))
  obtain ⟨closed,_,unique,_,_,_,_,_⟩ := facts pr hk E
  have own3 (x) (hx:x∈P) (hd:3∣x+1) : x=5 :=
    unique 3 (by norm_num) (by decide) (by decide) _ hx _ h5 hd (by decide)
  have own5 (x) (hx:x∈P) (hd:5∣x+1) : x=19 :=
    unique 5 (by norm_num) (by decide) (by decide) _ hx _ h19 hd (by decide)
  have no17 : 17∉P := fun h => by have := own3 17 h (by decide); omega
  have hh : p ≡ 1 [MOD 255] := head
  have hb : 257 ≡ 2 [MOD 255] := by decide
  have ha : 2^b*257^c ≡ 2^((b+c)%8) [MOD 255] := by
    calc
      _ ≡ 2^b*2^c [MOD 255] := (hb.pow c).mul_left _
      _ = 2^(b+c) := (pow_add ..).symm
      _ ≡ _ [MOD 255] := pow_cycle _
  have hr : q ≡ q%255 [MOD 255] := (Nat.mod_modEq _ _).symm
  have he := ((ha.mul hr).symm.trans (edge ▸ hh.add_right 1))
  apply residue_table ⟨(b+c)%8,Nat.mod_lt _ (by decide)⟩ ⟨q%255,Nat.mod_lt _ (by decide)⟩ he
  · change (q%255)%3=2 → q%255=5
    rw [Nat.mod_mod_of_dvd q (by decide : 3∣255)]
    intro h
    rcases child with hc|rfl
    · rw [own3 q hc (by omega)]
    · omega
  · change (q%255)%5=4 → q%255=19
    rw [Nat.mod_mod_of_dvd q (by decide : 5∣255)]
    intro h
    rcases child with hc|rfl
    · rw [own5 q hc (by omega)]
    · omega
  · change (q%255)%17 ≠ 16
    rw [Nat.mod_mod_of_dvd q (by decide : 17∣255)]
    intro h
    rcases child with hc|rfl
    · exact no17 (closed 17 (by norm_num) (by decide) (by decide) q hc (by omega))
    · omega

/-- A child relation including the terminal sentinel 1. -/
def Unary (P : Finset ℕ) (p q : ℕ) : Prop :=
  (q∈P ∨ q=1) ∧ ∃ b c : ℕ, p+1=2^b*257^c*q

theorem along_path {m e root v : ℕ} {P : Finset ℕ}
    (pr : ∀ t∈P,t.Prime ∧ t≠2)
    (E : (2^m+1)*(1+257^e)*∏t∈P,(t+1)=2^(m+1)*257^e*∏t∈P,t)
    (h5 : 5∈P) (h19 : 19∈P) (start : root%255=1)
    (path : Relation.ReflTransGen (Unary P) root v) : v%255=1 := by
  induction path with
  | refl => exact start
  | tail _ edge ih =>
    obtain ⟨child,b,c,h⟩ := edge
    exact (rigid_edge pr E h5 h19 child ih h).1

#print axioms rigid_edge
#print axioms along_path
end SingleLeaf255
