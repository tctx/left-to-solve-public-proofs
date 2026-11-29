import MixedCyclotomicTower

/-! Each cyclotomic quotient updates a five-entry residue table. This
computes the exact mod-11 signature, including for primes 2 or 3 mod 5. -/
namespace MixedCyclotomicSignature
open MixedCyclotomicTower
abbrev Sig := Fin 5 → Fin 11
def start (a : Fin 5) : Fin 11 := i11 (257^a.val+1)
def next (q : Fin 5) (f : Sig) (a : Fin 5) : Fin 11 := f (a*q) * (f a)^9
def table : List Nat → Sig
  | [] => start
  | q::qs => next (i5 q) (table qs)

/-- The expansion equation for adjoining a fresh prime describes each step. -/
inductive Chain : List Nat → (Nat→Nat) → Prop
  | base : Chain [] (fun a=>257^a+1)
  | step {qs F G q} (prev : Chain qs F) (eq : Quotient q F G) : Chain (q::qs) G

private theorem cancel : ∀ x y z : Fin 11, y≠0 → x*y=z → x=z*y^9 := by decide +kernel
private theorem nonzero : ∀ x y : Fin 11, x≠0 → y≠0 → x*y^9≠0 := by decide +kernel
private theorem base_value (a : Nat) : i11 (257^a+1)=start (i5 a) := by
  apply Fin.ext
  change (257^a+1)%11=(257^(a%5)+1)%11
  have z := Nat.mod_add_div a 5
  have h : 257^a%11=257^(a%5)%11 := by
    calc
      257^a%11 = (257^(a%5)*((257^5)^(a/5)))%11 := by rw [←Nat.pow_mul,←Nat.pow_add,z]
      _ = _ := by rw [Nat.mul_mod,Nat.pow_mod (257^5),show 257^5%11=1 by decide,Nat.one_pow]; simp
  rw [Nat.add_mod,h,←Nat.add_mod]

theorem units (qs : List Nat) (a : Fin 5) : table qs a ≠ 0 := by
  induction qs generalizing a with
  | nil => exact (by decide +kernel : ∀x : Fin 5,start x≠0) a
  | cons q qs ih => exact nonzero _ _ (ih _) (ih _)

theorem signature {qs F} (chain : Chain qs F) (a : Nat) : i11 (F a)=table qs (i5 a) := by
  induction chain generalizing a with
  | base => exact base_value a
  | @step qs F G q prev eq ih =>
    have h : i11 (G a)*i11 (F a)=i11 (F (a*q)) := by
      apply Fin.ext
      change ((G a%11)*(F a%11))%11=F (a*q)%11
      rw [←Nat.mul_mod,eq a]
    have product : i5 (a*q)=i5 a*i5 q := Fin.ext (Nat.mul_mod _ _ _)
    rw [ih,ih,product] at h
    exact cancel _ _ _ (units _ _) h

#print axioms signature
end MixedCyclotomicSignature
