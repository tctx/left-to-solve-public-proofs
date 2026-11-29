import MixedCyclotomicFourPowers

/-! Count nontrivial mod-11 values on an arbitrary interval of prime powers. -/
namespace MixedCyclotomicPhase
open MixedCyclotomicTower MixedCyclotomicSignature

def countPowers (F : Nat→Nat) (a q j n : Nat) : Nat :=
  ((List.range' j n).filter (fun i=>i11 (F (a*q^i)) != 1)).length

private theorem append_count (F a q j n k) : countPowers F a q j (n+k)=
    countPowers F a q j n + countPowers F a q (j+n) k := by
  simp only [countPowers,←List.range'_append_1,List.filter_append,List.length_append]

private theorem cap (F a q j n) : countPowers F a q j n≤n := by
  simpa only [countPowers,List.length_range'] using
    (List.length_filter_le (p:=fun i=>i11 (F (a*q^i)) != 1) (l:=List.range' j n))

theorem blocks {qs F a q} (mixed : Mixed qs) (chain : Chain qs F)
    (unit : i5 a≠0) (hq : allowed (i5 q)) (j k : Nat) :
    countPowers F a q j (4*k)=3*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,append_count,ih,Nat.mul_succ]
    apply congrArg (3*k+·)
    unfold countPowers
    rw [List.range'_eq_map_range,List.filter_map,List.length_map]
    exact four_powers mixed chain unit hq (j+4*k)

theorem density {qs F a q} (mixed : Mixed qs) (chain : Chain qs F)
    (unit : i5 a≠0) (hq : allowed (i5 q)) (j n : Nat) :
    3*n/4 ≤ countPowers F a q j n ∧ countPowers F a q j n ≤ (3*n+3)/4 := by
  let k := n/4
  let r := n%4
  have eq : n=4*k+r := by dsimp [k,r]; omega
  have rem : r<4 := Nat.mod_lt _ (by decide)
  have exact4 := blocks mixed chain unit hq j k
  have first : countPowers F a q j n=3*k+countPowers F a q (j+4*k) r := by
    conv => lhs; rw [eq,append_count,exact4]
  have one := blocks mixed chain unit hq (j+4*k) 1
  change countPowers F a q (j+4*k) 4=3 at one
  have split := append_count F a q (j+4*k) r (4-r)
  rw [show r+(4-r)=4 by omega,one] at split
  have rear := cap F a q (j+4*k+r) (4-r)
  have front := cap F a q (j+4*k) r
  omega

#print axioms density
end MixedCyclotomicPhase
