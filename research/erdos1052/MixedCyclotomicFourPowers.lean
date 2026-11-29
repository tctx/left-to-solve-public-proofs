import MixedCyclotomicPhase

/-! Four consecutive powers of an existing 2/3-mod-5 factor visit all
four unit exponent classes. In any mixed quotient chain exactly three of
the four resulting values are nontrivial modulo 11. -/
namespace MixedCyclotomicPhase
open MixedCyclotomicTower MixedCyclotomicSignature

private theorem mul5 (a b : Nat) : i5 (a*b)=i5 a*i5 b :=
  Fin.ext (Nat.mul_mod _ _ _)
private def cycle (a q : Fin 5) := [a,a*q,a*q*q,a*q*q*q]

private theorem card : ∀a q c : Fin 5, a≠0 → allowed q → c≠0 →
    ((cycle a q).filter (fun x=>x != c)).length=3 := by decide +kernel
private theorem units : ∀a q : Fin 5, a≠0 → allowed q →
    ∀x∈cycle a q,x≠0 := by decide +kernel
private theorem nonzeroMul : ∀a q : Fin 5,a≠0 → q≠0 → a*q≠0 := by decide +kernel

theorem four_powers {qs F a q} (mixed : Mixed qs) (chain : Chain qs F)
    (unit : i5 a≠0) (primeClass : allowed (i5 q)) (j : Nat) :
    (([0,1,2,3] : List Nat).filter (fun i=>i11 (F (a*q^(j+i)))!=1)).length=3 := by
  let b := a*q^j
  have nz : i5 b≠0 := by
    dsimp [b]
    induction j with
    | zero => simpa using unit
    | succ j ih =>
      rw [Nat.pow_succ,←Nat.mul_assoc,mul5]
      exact nonzeroMul _ _ ih (by rcases primeClass with h|h <;> rw [h] <;> decide)
  let xs := ([0,1,2,3] : List Nat)
  have same : xs.map (fun i=>i5 (a*q^(j+i)))=cycle (i5 b) (i5 q) := by
    have step (i : Nat) : i5 (a*q^(j+(i+1)))=i5 (a*q^(j+i))*i5 q := by
      rw [←Nat.add_assoc,Nat.pow_succ,←Nat.mul_assoc,mul5]
    change [i5 (a*q^(j+0)),i5 (a*q^(j+(0+1))),i5 (a*q^(j+(1+1))),i5 (a*q^(j+(2+1)))]=_
    rw [step 2,step 1,step 0]
    rfl
  have equiv (i : Nat) (hi : i∈xs) :
      (i11 (F (a*q^(j+i)))!=1) = (i5 (a*q^(j+i))!=phase qs) := by
    have mem : i5 (a*q^(j+i))∈cycle (i5 b) (i5 q) := same ▸ List.mem_map.mpr ⟨i,hi,rfl⟩
    have eq := (exact_exception mixed chain (units _ _ nz primeClass _ mem)).1
    exact Bool.eq_iff_iff.mpr (bne_iff_ne.trans ((not_congr eq).trans bne_iff_ne.symm))
  change (xs.filter _).length=3
  rw [List.filter_congr equiv]
  have c := card _ _ _ nz primeClass (exact_exception mixed chain unit).2
  rw [←same,List.filter_map,List.length_map] at c
  exact c
#print axioms four_powers
end MixedCyclotomicPhase
