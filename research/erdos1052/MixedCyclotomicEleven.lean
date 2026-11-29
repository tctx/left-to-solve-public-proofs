import Std

/-! A mixed cyclotomic layer contributes a nontrivial residue modulo 11.
When q is -1 modulo 5, its action inverts every fifth root of unity; the
mixed quotient then has residue X^(1-r) for X=257^a. -/
namespace MixedCyclotomicEleven

private def plus (a : Nat) := (257^(a%5)+1)%11

private theorem periodic (a : Nat) : (257^a+1)%11=plus a := by
  unfold plus
  have decomp := Nat.mod_add_div a 5
  have reduced : 257^a%11=257^(a%5)%11 := by
    calc
      257^a%11 = (257^(a%5)*((257^5)^(a/5)))%11 := by rw [←Nat.pow_mul,←Nat.pow_add,decomp]
      _ = _ := by
        rw [Nat.mul_mod,Nat.pow_mod (257^5),show 257^5%11=1 by decide,Nat.one_pow]
        simp
  rw [Nat.add_mod, reduced, ←Nat.add_mod]

private theorem test : ∀a q r : Fin 5, a.val≠0 → q.val=4 → r.val≠1 →
    plus (a.val*q.val*r.val)*plus a.val%11 ≠ plus (a.val*q.val)*plus (a.val*r.val)%11 := by
  decide +kernel

theorem mixed_residue {a q r H : Nat} (unit : a%5≠0) (inverse : q%5=4) (moves : r%5≠1)
    (factor : H*((257^(a*q)+1)*(257^(a*r)+1)) = (257^(a*q*r)+1)*(257^a+1)) :
    H%11≠1 := by
  intro one
  have eq := congrArg (fun n=>n%11) factor
  have bad := test ⟨a%5,Nat.mod_lt _ (by decide)⟩ ⟨q%5,Nat.mod_lt _ (by decide)⟩
    ⟨r%5,Nat.mod_lt _ (by decide)⟩ unit inverse moves
  change H*((257^(a*q)+1)*(257^(a*r)+1))%11 = _ at eq
  rw [Nat.mul_mod H,one,Nat.one_mul,Nat.mod_mod,Nat.mul_mod,Nat.mul_mod (257^(a*q*r)+1)] at eq
  simp only [periodic] at eq
  apply bad
  simpa only [plus,Nat.mul_mod,Nat.mod_mod] using eq.symm

#print axioms mixed_residue
end MixedCyclotomicEleven
