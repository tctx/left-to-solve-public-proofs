import MixedCyclotomicSignature

/-! Each cyclotomic quotient updates a seven-entry residue table. This
computes the exact mod-29 signature, including for primes 2 or 3 mod 7. -/
namespace MixedSevenExact
open MixedCyclotomicSignature (Chain)
abbrev i7 (n : Nat) : Fin 7 := ⟨n%7,Nat.mod_lt _ (by decide)⟩
abbrev i29 (n : Nat) : Fin 29 := ⟨n%29,Nat.mod_lt _ (by decide)⟩
abbrev Sig := Fin 7 → Fin 29
def start (a : Fin 7) : Fin 29 := i29 (257^a.val+1)
def next (q : Fin 7) (f : Sig) (a : Fin 7) : Fin 29 := f (a*q) * (f a)^27
def table : List Nat → Sig
  | [] => start
  | q::qs => next (i7 q) (table qs)

set_option maxHeartbeats 5000000 in
private theorem cancel : ∀ x y z : Fin 29, y≠0 → x*y=z → x=z*y^27 := by decide +kernel
private theorem nonzero : ∀ x y : Fin 29, x≠0 → y≠0 → x*y^27≠0 := by decide +kernel
private theorem base_value (a : Nat) : i29 (257^a+1)=start (i7 a) := by
  apply Fin.ext
  change (257^a+1)%29=(257^(a%7)+1)%29
  have z := Nat.mod_add_div a 7
  have h : 257^a%29=257^(a%7)%29 := by
    calc
      257^a%29 = (257^(a%7)*((257^7)^(a/7)))%29 := by rw [←Nat.pow_mul,←Nat.pow_add,z]
      _ = _ := by rw [Nat.mul_mod,Nat.pow_mod (257^7),show 257^7%29=1 by decide,Nat.one_pow]; simp
  rw [Nat.add_mod,h,←Nat.add_mod]

theorem units (qs : List Nat) (a : Fin 7) : table qs a ≠ 0 := by
  induction qs generalizing a with
  | nil => exact (by decide +kernel : ∀x : Fin 7,start x≠0) a
  | cons q qs ih => exact nonzero _ _ (ih _) (ih _)

theorem signature {qs F} (chain : Chain qs F) (a : Nat) : i29 (F a)=table qs (i7 a) := by
  induction chain generalizing a with
  | base => exact base_value a
  | @step qs F G q prev eq ih =>
    have h : i29 (G a)*i29 (F a)=i29 (F (a*q)) := by
      apply Fin.ext
      change ((G a%29)*(F a%29))%29=F (a*q)%29
      rw [←Nat.mul_mod,eq a]
    have product : i7 (a*q)=i7 a*i7 q := Fin.ext (Nat.mul_mod _ _ _)
    rw [ih,ih,product] at h
    exact cancel _ _ _ (units _ _) h


private def rows : Array (Array (Fin 29)) := #[#[1,26,17,24,25,21,8],#[1,21,9,14,2,4,14],#[1,20,8,11,2,27,25],#[1,2,14,6,28,19,14],#[1,3,1,12,10,23,2],#[1,4,2,17,11,14,5],#[1,4,10,10,8,26,28],#[1,17,26,1,25,18,21],#[1,12,22,26,10,9,15],#[1,7,2,12,27,11,20],#[1,10,10,5,9,27,26],#[1,15,20,2,3,24,26],#[1,17,24,26,15,16,3],#[1,22,11,21,3,21,5],#[1,26,11,24,7,19,18],#[1,21,28,21,11,9,2],#[1,1,27,11,14,12,20],#[1,11,19,13,5,17,21],#[1,27,26,28,5,27,15],#[1,15,24,3,17,1,10],#[1,6,27,8,12,15,22],#[1,11,18,7,23,12,19],#[1,27,22,15,27,13,18],#[1,7,14,15,8,11,16],#[1,16,8,14,17,15,25],#[1,19,14,13,6,3,3],#[1,19,23,10,15,16,2],#[1,28,19,11,3,3,22],#[1,18,21,7,1,19,12],#[1,2,13,3,19,4,17],#[1,15,13,8,18,28,18],#[1,16,17,27,8,14,1],#[1,18,12,6,9,26,8],#[1,10,20,2,19,23,12],#[1,6,18,10,18,8,4],#[1,21,26,25,23,8,19]]
private def row (m n : Fin 6) (a : Fin 7) := (rows[6*m.val+n.val]!)[a.val]!
private def twist (f : Bool) (z : Fin 29) := if f then z^27 else z
abbrev allowed (r : Fin 7) := r=2 ∨ r=3 ∨ r=4 ∨ r=5
private def order3 (r : Fin 7) := r==2 || r==4
private def inverted (r : Fin 7) := r==4 || r==5
private def rotate (r : Fin 7) : Fin 7 := if inverted r then r else 1

/-- m counts the classes 2 and 4; n counts 3 and 5, both modulo 6.
The rotation accumulates 4 for class 4 and 5 for class 5. -/
structure State where
  m : Fin 6
  n : Fin 6
  u : Fin 7
  inv : Bool
def initial : State := ⟨0,0,1,false⟩
def step (s : State) (r : Fin 7) : State :=
  ⟨s.m+(if order3 r then 1 else 0),s.n+(if order3 r then 0 else 1),
    s.u*rotate r,s.inv.xor (inverted r)⟩
def state : List Nat→State
  | [] => initial
  | q::qs => step (state qs) (i7 q)
def exceptionalAt (m : Fin 6) : Fin 7 := (#[2,3,1,5,4,6] : Array (Fin 7))[m.val]!

private theorem entry : ∀a : Fin 7,a≠0 → start a=row 0 0 a := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem transTable : ∀m n : Fin 6,∀r a : Fin 7,allowed r → a≠0 →
    next r (row m n) a=twist (inverted r) (row (m+(if order3 r then 1 else 0))
    (n+(if order3 r then 0 else 1)) (a*rotate r)) := by decide +kernel
private theorem criterion : ∀m n : Fin 6,∀a : Fin 7,a≠0 →
    (row m n a=1 ↔ 3*m+n=4 ∧ a=exceptionalAt m) := by decide +kernel
private theorem quotient_twist : ∀f : Bool,∀x y : Fin 29,
    twist f x*(twist f y)^27=twist f (x*y^27) := by decide +kernel
private theorem combine : ∀f g : Bool,∀x : Fin 29,twist f (twist g x)=twist (f.xor g) x := by decide +kernel
private theorem twist_one : ∀f : Bool,∀x : Fin 29,twist f x=1 ↔ x=1 := by decide +kernel
private theorem nz : ∀x y : Fin 7,x≠0 → y≠0 → x*y≠0 := by decide +kernel
private theorem move : ∀r : Fin 7,allowed r → r≠0 ∧ rotate r≠0 := by decide +kernel
private theorem swap (a r u : Fin 7) : (a*r)*u=(a*u)*r :=
  (by decide +kernel : ∀a r u : Fin 7,(a*r)*u=(a*u)*r) a r u
private theorem assoc (a r u : Fin 7) : (a*r)*u=a*(r*u) :=
  (by decide +kernel : ∀a r u : Fin 7,(a*r)*u=a*(r*u)) a r u

private theorem normal (qs : List Nat) (ok : ∀q∈qs,allowed (i7 q)) :
    (state qs).u≠0 ∧ ∀a : Fin 7,a≠0 → table qs a=
      twist (state qs).inv (row (state qs).m (state qs).n (a*(state qs).u)) := by
  induction qs with
  | nil =>
    refine ⟨by decide,?_⟩
    intro a ha
    simpa only [state,initial,table,twist,Bool.false_eq_true,if_false,Fin.mul_one] using entry a ha
  | cons q qs ih =>
    have qok := ok q (by simp)
    have mover := move _ qok
    obtain ⟨un,prev⟩ := ih (fun p hp=>ok p (List.mem_cons_of_mem q hp))
    let s := state qs
    have su : s.u≠0 := un
    refine ⟨nz _ _ su mover.2,?_⟩
    intro a ha
    change (table qs (a*i7 q))*(table qs a)^27=_
    rw [prev _ (nz _ _ ha mover.1),prev _ ha,quotient_twist,swap a (i7 q) (state qs).u]
    change twist s.inv (next (i7 q) (row s.m s.n) (a*s.u))=_
    rw [transTable _ _ _ _ qok (nz _ _ ha su),combine,assoc]
    rfl

theorem exact_exception {qs F a} (chain : Chain qs F) (ok : ∀q∈qs,allowed (i7 q)) (unit : i7 a≠0) :
    i29 (F a)=1 ↔ 3*(state qs).m+(state qs).n=4 ∧ i7 a*(state qs).u=exceptionalAt (state qs).m := by
  obtain ⟨un,vals⟩ := normal qs ok
  rw [signature chain,vals _ unit,twist_one,criterion _ _ _ (nz _ _ unit un)]

theorem at_most_one {qs F a b} (chain : Chain qs F) (ok : ∀q∈qs,allowed (i7 q))
    (ha : i7 a≠0) (hb : i7 b≠0) (oneA : i29 (F a)=1) (oneB : i29 (F b)=1) : i7 a=i7 b := by
  have eqA := ((exact_exception chain ok ha).mp oneA).2
  have eqB := ((exact_exception chain ok hb).mp oneB).2
  exact (by decide +kernel : ∀x y z : Fin 7,z≠0 → x*z=y*z → x=y) _ _ _ (normal qs ok).1 (eqA.trans eqB.symm)

theorem order_three_classes (qs : List Nat) (small : ∀p∈qs,i7 p=2 ∨ i7 p=4) :
    (state qs).n=0 := by
  induction qs with
  | nil => rfl
  | cons p qs ih =>
    have prev := ih (fun q h=>small q (List.mem_cons_of_mem p h))
    have first := small p (by simp)
    rcases first with h|h <;> simp [state,step,order3,h,prev]

#print axioms exact_exception
#print axioms at_most_one
end MixedSevenExact
