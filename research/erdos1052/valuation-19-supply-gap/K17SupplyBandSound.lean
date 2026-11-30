import K17SupplyBand
import K18SupplyBandSound
import OrdinaryShiftGcd

namespace K17SupplyBand
open Finset LargestChildForest RepeatedPhysicalWeight

theorem choice_mem {S : Finset ℕ} {xs : List ℕ} (sub : ∀q∈S,q∈xs)
    (cop : (S : Set ℕ).Pairwise Nat.Coprime) : (∏q∈S,q,∑q∈S,q)∈choices xs := by
  classical
  induction xs generalizing S with
  | nil =>
    have e : S=∅ := eq_empty_iff_forall_notMem.mpr (fun p hp=>by simpa using sub p hp)
    simp [choices,e]
  | cons a xs ih =>
    rw [choices,List.mem_append]
    by_cases ha : a∈S
    · have rest : ∀q∈S.erase a,q∈xs := fun q hq=>
        (List.mem_cons.mp (sub q (mem_of_mem_erase hq))).resolve_left (ne_of_mem_erase hq)
      have cc : (S.erase a : Set ℕ).Pairwise Nat.Coprime :=
        fun i hi j hj ne=>cop (mem_of_mem_erase hi) (mem_of_mem_erase hj) ne
      have product : a.Coprime (∏q∈S.erase a,q) := Nat.coprime_prod_right_iff.mpr
        (fun q hq=>cop ha (mem_of_mem_erase hq) (ne_of_mem_erase hq).symm)
      exact Or.inr (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨ih rest cc,beq_iff_eq.mpr product⟩,
        Prod.ext (mul_prod_erase S id ha) (add_sum_erase S id ha)⟩)
    · exact Or.inl (ih (fun q hq=>(List.mem_cons.mp (sub q hq)).resolve_left (fun e=>ha (e ▸ hq))) cop)

theorem in_bucket {v : ℕ} (S : Finset ℕ) (sub : ∀p∈S,p∈allowed ∧ p%M=v%M)
    (cop : (S : Set ℕ).Pairwise Nat.Coprime) : (∏q∈S,q,∑q∈S,q)∈choices (bucket v) :=
  choice_mem (fun q hq=>List.mem_filter.mpr ⟨(sub q hq).1,beq_iff_eq.mpr (sub q hq).2⟩) cop

theorem no_zero {v : ℕ} (hv : v∈allowed) (S : Finset ℕ) (sub : ∀p∈S,p∈allowed ∧ p%M=v%M)
    (cop : (S : Set ℕ).Pairwise Nat.Coprime) (pos : 0<∑q∈S,q) : (∑q∈S,q)%257≠0 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp buckets v hv : good v=true) _ (in_bucket S sub cop)
  simpa [Nat.ne_of_gt pos] using h

theorem no_tie (S : Finset ℕ) (sub : ∀p∈S,p∈allowed ∧ p%M=1%M)
    (cop : (S : Set ℕ).Pairwise Nat.Coprime) : (∑q∈S,q)%257≠128 ∧ (∑q∈S,q)%257≠129 := by
  have h := List.all_eq_true.mp tied _ (in_bucket S sub cop)
  simpa using h

theorem no_free {v p : ℕ} (hv : v∈allowed) (h : v%M=1) (prime : p.Prime)
    (large : 89<p) (shape : p+1=2*v) : False := by
  have mem : v∈bucket 1 := List.mem_filter.mpr ⟨hv,beq_iff_eq.mpr h⟩
  have hit := List.all_eq_true.mp base v mem
  have cases : v=1 ∨ (2*v-1)%89=0 ∨ (2*v-1)%19=0 := by simpa using hit
  have p_eq : 2*v-1=p := by omega
  rw [p_eq] at cases
  rcases cases with one|a|b
  · omega
  · have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 89) prime).mp (Nat.dvd_of_mod_eq_zero a)
    omega
  · have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 19) prime).mp (Nat.dvd_of_mod_eq_zero b)
    omega

theorem coprime_supply {T : Finset ℕ} {F c p q : ℕ} (G : Forest T F c)
    (pm : p∈T) (qm : q∈T) (ne : p≠q) : (supply T p).Coprime (supply T q) := by
  have prime := fun w hw=>(G.ordinary w hw).1
  have cop := OrdinaryShiftGcd.coprime (P:=T) (a:=p+1) (b:=q+1) prime
    (fun w hw hp hq=>ne (G.owner w hw p pm q qm hp hq))
  rw [OrdinaryShiftGcd.factors T (p+1) prime,OrdinaryShiftGcd.factors T (q+1) prime] at cop
  exact cop
#print axioms no_zero
#print axioms no_tie
#print axioms no_free
end K17SupplyBand
