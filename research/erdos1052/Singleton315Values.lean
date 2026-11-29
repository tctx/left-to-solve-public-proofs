import MixedCyclotomicValue
import MixedCyclotomicPowerDensity

/-! At valuation k≥19, the singleton quotient of a prime index avoids the
unary escape residues modulo 11, 19, or 29 unless q is one modulo 315. -/
namespace Singleton315Values
open MixedCyclotomicEleven
open private MixedCyclotomicEleven.expand_value MixedCyclotomicEleven.two from MixedCyclotomicValue

private def squareRem (p : ℕ) : ℕ→ℕ
  | 0 => 257%p
  | k+1 => (squareRem p k*squareRem p k)%p

private theorem squareRem_eq (p k : ℕ) : squareRem p k=(257:ℕ)^(2^k)%p := by
  induction k with
  | zero => simp [squareRem]
  | succ k ih =>
    simp only [squareRem,ih,pow_succ 2 k,pow_mul,pow_two]
    exact (Nat.mul_mod _ _ _).symm

theorem big_dyadic {k : ℕ} (hk : 19≤k) : (257:ℕ)^(2^k) ≡ 1 [MOD 134217728] := by
  have h : (257:ℕ)^(2^19) ≡ 1 [MOD 134217728] := by
    change (257:ℕ)^(2^19)%134217728=1
    rw [←squareRem_eq]
    decide +kernel
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa only [pow_add,pow_mul,one_pow] using h.pow (2^t)

private def Good (p d : ℕ) (roots fail : List ℕ) : Prop :=
    squareRem p 19∈roots ∧
    ∀x : Fin p,x.val∈roots → (x.val*x.val)%p∈roots ∧ x.val^d%p=1 ∧
    ∀t : Fin d,t.val≠1 → ∀z : Fin p,z.val∈fail →
      z.val*(x.val+1)%p≠(x.val^t.val+1)%p

private theorem good11 : Good 11 5 [3,4,5,9] [1] := by unfold Good; decide +kernel
private theorem good19 : Good 19 9 [5,6,17,4,16,9] [1] := by unfold Good; decide +kernel
private theorem good29 : Good 29 7 [16,24,25] [1,15] := by unfold Good; decide +kernel

private theorem quotient_mod {p d k q F : ℕ} {roots fail : List ℕ}
    (pp : 1<p) (dp : 0<d) (hk : 19≤k) (table : Good p d roots fail) (move : q%d≠1)
    (prod : F*(257^(2^k)+1)=(257^(2^k))^q+1) :
    F%p∉fail := by
  let B := (257:ℕ)^(2^k)
  let x : Fin p := ⟨B%p,Nat.mod_lt _ (by omega)⟩
  have all (m : ℕ) (hm : 19≤m) : squareRem p m∈roots := by
    induction m,hm using Nat.le_induction with
    | base => exact table.1
    | succ m hm ih =>
      have lt : squareRem p m<p := by rw [squareRem_eq]; exact Nat.mod_lt _ (by omega)
      exact (table.2 ⟨_,lt⟩ ih).1
  have known := table.2 x (by simpa only [x,B,squareRem_eq] using all k hk)
  have per : B^d ≡ 1 [MOD p] := by
    have hx := (Nat.mod_modEq B p).symm.pow d
    exact hx.trans (by change x.val^d%p=1%p; simpa [Nat.mod_eq_of_lt pp] using known.2.1)
  have per' := (per.pow (q/d)).mul_left (B^(q%d))
  have small : B^q ≡ B^(q%d) [MOD p] := by
    simpa only [←pow_mul,←pow_add,one_pow,mul_one,Nat.mod_add_div] using per'
  have eq : (F%p)*(x.val+1) ≡ x.val^(q%d)+1 [MOD p] := by
    calc
      _ ≡ F*(B+1) [MOD p] := (Nat.mod_modEq F p).mul ((Nat.mod_modEq B p).add_right 1)
      _ = B^q+1 := prod
      _ ≡ x.val^(q%d)+1 [MOD p] := (small.trans ((Nat.mod_modEq B p).symm.pow _)).add_right 1
  intro bad
  exact known.2.2 ⟨q%d,Nat.mod_lt _ dp⟩ move ⟨F%p,Nat.mod_lt _ (by omega)⟩ bad eq

theorem mod_cut {q k : ℕ} (prime : q.Prime) (odd : q≠2) (hk : 19≤k) (move : q%315≠1) :
    let F := value (2*q) (257^(2^k))
    F%11≠1 ∨ F%19≠1 ∨ (F%29≠1 ∧ F%29≠15) := by
  let F := value (2*q) (257^(2^k))
  have fresh : ¬q∣2 := fun d=>odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d)
  have prod : F*(257^(2^k)+1)=(257^(2^k))^q+1 := by
    simpa only [F,MixedCyclotomicEleven.two] using MixedCyclotomicEleven.expand_value prime fresh (257^(2^k))
  change F%11≠1 ∨ F%19≠1 ∨ (F%29≠1 ∧ F%29≠15)
  by_cases a : q%5=1
  · by_cases b : q%9=1
    · have c : q%7≠1 := by
        intro z
        have test : ∀r : Fin 315,r.val%5=1 → r.val%9=1 → r.val%7=1 → r.val=1 := by decide +kernel
        apply move
        apply test ⟨q%315,Nat.mod_lt _ (by decide)⟩
        · simpa only [Nat.mod_mod_of_dvd _ (by decide : 5∣315)] using a
        · simpa only [Nat.mod_mod_of_dvd _ (by decide : 9∣315)] using b
        · simpa only [Nat.mod_mod_of_dvd _ (by decide : 7∣315)] using z
      have val := quotient_mod (by decide) (by decide) hk good29 c prod
      exact Or.inr (Or.inr ⟨fun h=>val (by simp [h]),fun h=>val (by simp [h])⟩)
    · have val := quotient_mod (by decide) (by decide) hk good19 b prod
      exact Or.inr (Or.inl (fun h=>val (by simp [h])))
  · have val := quotient_mod (by decide) (by decide) hk good11 a prod
    exact Or.inl (fun h=>val (by simp [h]))

#print axioms big_dyadic
#print axioms mod_cut
end Singleton315Values
