import Std

/-! Each pair represents one normalized phase at the two primes 23 and 53.
The tests use only the first 27 possible vertices of the dyadic descent. -/
namespace Mixed1971BlockDensity

private def witnesses23 := #[27,27,5,27,6,27,1,3,27,27,27]
private def witnesses53 := #[27,21,26,10,27,27,27,2,25,27,27,16,10]
def w23 (a : Fin 11) : Nat := witnesses23[a.val]!
def w53 (b : Fin 13) : Nat := witnesses53[b.val]!

private def cert (p m base a j : Nat) : Bool :=
  let x := base^a%p
  let den := ((x^(19%m)%p+1)*(x^(71%m)%p+1))%p
  let num := ((x^((19*71)%m)%p+1)*(x+1))%p
  den != 0 && (num+(2^j-1)*den)%p==0

theorem witness23 : ∀a : Fin 11,w23 a<27 → cert 23 11 3 a.val (w23 a) := by decide +kernel
theorem witness53 : ∀b : Fin 13,w53 b<27 → cert 53 13 15 b.val (w53 b) := by decide +kernel

def miss (a : Fin 11) (b : Fin 13) : Bool := w23 a==27 && w53 b==27

/-- Equal-sized phase classes. -/
theorem independent_count :
    ((List.finRange 11).map (fun a=>((List.finRange 13).filter (fun b=>
       a != 0 && b != 0 && miss a b)).length)).sum=30 := by decide +kernel

private def pm (p : Nat) : Nat → Nat → Nat
  | _,0 => 1
  | r,i+1 => (pm p r i*r)%p

private def axis (r : Nat) (a : Fin 11) (b : Fin 13) :=
  ((List.range 60).filter (fun i=>miss
    ⟨(a.val*pm 11 r i)%11,Nat.mod_lt _ (by decide)⟩
    ⟨(b.val*pm 13 r i)%13,Nat.mod_lt _ (by decide)⟩)).length

set_option maxHeartbeats 8000000 in
theorem axes : ∀a : Fin 11,∀b : Fin 13,a≠0 → b≠0 →
    axis 19 a b≤16 ∧ axis 71 a b≤20 := by decide +kernel

#print axioms witness23
#print axioms witness53
#print axioms independent_count
#print axioms axes
end Mixed1971BlockDensity
