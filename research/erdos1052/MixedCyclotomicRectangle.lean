import MixedPhaseRectangle
namespace MixedCyclotomicPhase.Rectangle
open MixedCyclotomicPhase MixedCyclotomicSignature MixedCyclotomicTower

def rowCount (F : Nat→Nat) (r : Nat) : Nat→Nat→Nat
  | 0,_ => 0
  | m+1,b => (if i11 (F b)=1 then 0 else 1) + rowCount F r m (b*r)

def gridCount (F : Nat→Nat) (q r : Nat) : Nat→Nat→Nat→Nat
  | 0,_,_ => 0
  | n+1,m,b => rowCount F r m b + gridCount F q r n m (b*q)

private theorem mul5 (x y : Nat) : i5 (x*y)=i5 x*i5 y := Fin.ext (Nat.mul_mod _ _ _)
private theorem moving_unit : ∀x s : Fin 5,x≠0→allowed s→x*s≠0 := by decide +kernel

private theorem rowCount_eq {qs F} (mix : Mixed qs) (chain : Chain qs F)
    {r : Nat} (hr : allowed (i5 r)) (m b : Nat) (hb : i5 b≠0) :
    rowCount F r m b=row (i5 r) (phase qs) m (i5 b) := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    have ex := (exact_exception mix chain hb).1
    have next : i5 (b*r)≠0 := mul5 b r ▸ moving_unit _ _ hb hr
    simp only [rowCount,row,hit,propext ex,ih _ next,mul5]

theorem gridCount_eq {qs F} (mix : Mixed qs) (chain : Chain qs F)
    {q r : Nat} (hq : allowed (i5 q)) (hr : allowed (i5 r)) (n m b : Nat) (hb : i5 b≠0) :
    gridCount F q r n m b=rect (i5 q) (i5 r) (phase qs) n m (i5 b) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    have next : i5 (b*q)≠0 := mul5 b q ▸ moving_unit _ _ hb hq
    simp only [gridCount,rect,rowCount_eq mix chain hr m b hb,ih _ next,mul5]

theorem mixed_density {qs F} (mix : Mixed qs) (chain : Chain qs F)
    {q r : Nat} (hq : allowed (i5 q)) (hr : allowed (i5 r)) (n m b : Nat) (hb : i5 b≠0) :
    Near n m (gridCount F q r n m b) := by
  rw [gridCount_eq mix chain hq hr n m b hb]
  exact density _ _ _ _ hb hq hr (exact_exception mix chain hb).2 n m

#print axioms mixed_density
end MixedCyclotomicPhase.Rectangle
