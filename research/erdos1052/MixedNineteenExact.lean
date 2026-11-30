import MixedCyclotomicSignature

/-! Each cyclotomic quotient updates a nine-entry residue table. This
computes the exact mod-19 signature, at even sources for every prime class. -/
namespace MixedNineteenExact
open MixedCyclotomicSignature (Chain)
abbrev i9 (n : Nat) : Fin 9 := ⟨n%9,Nat.mod_lt _ (by decide)⟩
abbrev i19 (n : Nat) : Fin 19 := ⟨n%19,Nat.mod_lt _ (by decide)⟩
abbrev Sig := Fin 9 → Fin 19
def start (a : Fin 9) : Fin 19 := i19 (66049^a.val+1)
def next (q : Fin 9) (f : Sig) (a : Fin 9) : Fin 19 := f (a*q) * (f a)^17
def table : List Nat → Sig
  | [] => start
  | q::qs => next (i9 q) (table qs)

set_option maxHeartbeats 3000000 in
private theorem cancel : ∀ x y z : Fin 19, y≠0 → x*y=z → x=z*y^17 := by decide +kernel
private theorem nonzero : ∀ x y : Fin 19, x≠0 → y≠0 → x*y^17≠0 := by decide +kernel
private theorem base_value (a : Nat) : i19 (66049^a+1)=start (i9 a) := by
  apply Fin.ext
  change (66049^a+1)%19=(66049^(a%9)+1)%19
  have z := Nat.mod_add_div a 9
  have h : 66049^a%19=66049^(a%9)%19 := by
    calc
      66049^a%19 = (66049^(a%9)*((66049^9)^(a/9)))%19 := by rw [←Nat.pow_mul,←Nat.pow_add,z]
      _ = _ := by rw [Nat.mul_mod,Nat.pow_mod (66049^9),show 66049^9%19=1 by decide,Nat.one_pow]; simp
  rw [Nat.add_mod,h,←Nat.add_mod]

theorem units (qs : List Nat) (a : Fin 9) : table qs a ≠ 0 := by
  induction qs generalizing a with
  | nil => exact (by decide +kernel : ∀x : Fin 9,start x≠0) a
  | cons q qs ih => exact nonzero _ _ (ih _) (ih _)

theorem signature {qs F} (chain : Chain qs F) (a : Nat) : i19 (F (2*a))=table qs (i9 a) := by
  induction chain generalizing a with
  | base => simpa only [Nat.pow_mul,show 257^2=66049 by decide,table] using base_value a
  | @step qs F G q prev eq ih =>
    have h : i19 (G (2*a))*i19 (F (2*a))=i19 (F (2*(a*q))) := by
      apply Fin.ext
      change ((G (2*a)%19)*(F (2*a)%19))%19=F (2*(a*q))%19
      rw [←Nat.mul_mod,eq (2*a),Nat.mul_assoc]
    have product : i9 (a*q)=i9 a*i9 q := Fin.ext (Nat.mul_mod _ _ _)
    rw [ih,ih,product] at h
    exact cancel _ _ _ (units _ _) h


private def rows : Array (Array (Fin 19)) := #[#[2,6,7,12,18,10,8,17,5],#[1,17,8,7,14,12,11,14,11],#[1,8,9,7,12,15,11,7,15],#[1,4,16,7,9,17,11,6,5],#[1,15,16,7,13,3,11,9,3],#[1,13,14,7,6,17,11,13,3],#[1,9,3,7,15,3,11,13,16],#[1,9,5,7,6,16,11,4,17],#[1,6,17,7,4,5,11,9,16],#[1,15,2,7,9,5,11,13,3],#[1,4,14,7,10,3,11,13,17],#[1,13,5,7,15,3,11,9,2],#[1,13,3,7,4,17,11,10,14],#[1,9,14,7,13,3,11,15,17],#[1,13,17,7,15,14,11,9,3],#[1,15,3,7,9,17,11,13,14],#[1,10,5,7,13,3,11,4,2],#[1,13,2,7,4,5,11,10,3],#[1,4,3,7,10,2,11,13,5],#[1,10,14,7,6,16,11,15,2],#[1,6,2,7,15,14,11,10,16],#[1,15,16,7,10,2,11,6,14]]
private def transitions : Array (Array (Fin 22)) := #[#[1,2,3],#[4,5,3],#[5,6,7],#[3,7,8],#[9,10,3],#[10,11,7],#[11,12,8],#[7,8,3],#[8,3,7],#[13,14,3],#[14,15,7],#[15,13,8],#[13,14,3],#[16,17,3],#[17,18,7],#[18,16,8],#[19,20,3],#[20,21,7],#[21,19,8],#[13,14,3],#[14,15,7],#[15,13,8]]

private def row (j : Fin 22) (a : Fin 9) : Fin 19 := (rows[j.val]!)[a.val]!
private def following (j : Fin 22) (r : Fin 9) : Fin 22 :=
  (transitions[j.val]!)[if r=2 then 0 else if r=5 then 1 else 2]!
abbrev supported (r : Fin 9) := r=2 ∨ r=5 ∨ r=8

private theorem entry : ∀a : Fin 9,start a=row 0 a := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem transition : ∀j : Fin 22,∀r a : Fin 9,supported r →
    next r (row j) a=row (following j r) a := by decide +kernel
private theorem obstruction : ∀j : Fin 22,∀a : Fin 9,a≠0 → row j a≠1 := by decide +kernel

def index : List Nat → Fin 22
  | [] => 0
  | q::qs => following (index qs) (i9 q)

private theorem state (qs : List Nat) (ok : ∀p∈qs,supported (i9 p)) :
    ∀a : Fin 9,table qs a=row (index qs) a := by
  induction qs with
  | nil => exact entry
  | cons q qs ih =>
    have prev :=  ih (fun p hp=>ok p (List.mem_cons_of_mem q hp))
    intro a
    change (table qs (a*i9 q))*(table qs a)^17=_
    rw [prev,prev]
    exact transition _ _ a (ok q (by simp))

theorem excludes {qs F} (ch : Chain qs F) (ok : ∀p∈qs,supported (i9 p)) {a : Nat} (unit : i9 a≠0) :
    i19 (F (2*a))≠1 := by
  rw [signature ch,state qs ok]
  exact obstruction _ _ unit

/-- The sixth power is the cubic character in the multiplicative group of
the field with nineteen elements. After two class-2 updates it is x^(3a),
where x is the primitive ninth root 257² modulo 19. -/
def cubicPhase (a : Fin 9) : Fin 19 := i19 (66049^(3*a.val))

theorem cubic_seed : ∀a : Fin 9,(next 2 (next 2 start) a)^6=cubicPhase a := by decide +kernel

private theorem cubic_hom : ∀x y : Fin 19,(x*y^17)^6=x^6*(y^6)^17 := by decide +kernel
private theorem cubic_fixed : ∀r a : Fin 9,supported r → cubicPhase (a*r)*(cubicPhase a)^17=cubicPhase a :=
  by decide +kernel

theorem cubic_preserved (f : Sig) (h : ∀a,(f a)^6=cubicPhase a) {r : Fin 9} (ok : supported r) :
    ∀a,(next r f a)^6=cubicPhase a := by
  intro a
  unfold next
  rw [cubic_hom,h,h,cubic_fixed r a ok]

#print axioms cubic_seed
#print axioms cubic_preserved
#print axioms signature
#print axioms excludes
end MixedNineteenExact
